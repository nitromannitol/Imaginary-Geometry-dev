import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N5_3ShoreGeometry
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N19_2

/-!
# Node 27.4, part 11: single-pocket structure and positive-probability rational two-slit cut

Derives the concrete positive-probability cut event on the common-root reference pair `(L, R, h₀)`:
* `exists_single_pocket_of_interior`: any simple half-chord `c` staying in `half` on `Ioo 0 1`
  has a single full pocket `p` on each side `s` with `p.first = 0`, `p.last = 1`, `p.side = s`.
* `exists_good_rat_cut_of_pasted`: given `(a₀, b₀)` with `a₀` interior, single pocket `p` on side `e`,
  `p.follows b₀`, and `b̃ = p.branch b₀` simple with `noRealInterval b̃ e.opp`, there exists a
  rational pair `(q₁, q₂) ∈ (ℚ ∩ Ioo 0 1)²` such that `a₀[q₁, 1]` is disjoint from `b₀[0, q₂]`
  and `b₀(q₂) ∉ a₀.trace` (so both tips `a₀(q₁)` and `b₀(q₂)` are strictly separated from the
  opposite initial slits and lie in the closure of the unbounded complement).
* `exists_pos_prob_rat_cut_of_ae`: extracts a deterministic rational pair `(q₁, q₂)` of
  strictly positive probability on any probability space satisfying the a.s. pasted interior conditions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Single full pocket for an interior simple half-chord -/

theorem disjoint_half_sideShore (s : Side) : Disjoint half (N5_3.sideShore s) := by
  rw [Set.disjoint_left]
  intro p hp hs
  obtain ⟨z, hz, rfl⟩ := hp
  rcases N5_3.shore_cases hs with hpol | ⟨x, -, hrx⟩
  · exact OnePoint.coe_ne_infty z hpol
  · have hzx := OnePoint.coe_injective hrx
    have : (0 : ℝ) < (x : ℂ).im := hzx ▸ hz
    simp at this

/-- Every simple half-chord `c` staying strictly in `half` on `Ioo 0 1` has a pocket `p` on
side `s` with `p.first = 0`, `p.last = 1`, and `p.side = s`. -/
theorem exists_single_pocket_of_interior {c : Curve} (hc_simp : c.Simple) (hc_chord : halfChord c)
    (hc_int : MapsTo c.run (Ioo 0 1) half) (s : Side) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first = 0 ∧ p.last = 1 := by
  let x₀ : ℝ := s.sign
  have hx₀_ray : x₀ ∈ s.ray := by
    cases s <;> simp [x₀, Side.sign, Side.ray]
  have hx₀_ne : x₀ ≠ 0 := by cases s <;> simp [x₀, Side.sign]
  have hx₀_miss : realPt x₀ ∉ c.trace := by
    rintro ⟨t, ht, hct⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · have h0 : pt (0 : ℂ) = realPt x₀ := hc_chord.1.symm.trans hct
      have : (0 : ℂ) = (x₀ : ℂ) := OnePoint.coe_injective h0
      exact hx₀_ne (by exact_mod_cast this.symm)
    · rcases ht.2.eq_or_lt with rfl | ht1
      · have h1 : pole = realPt x₀ := hc_chord.2.1.symm.trans hct
        exact OnePoint.coe_ne_infty (x₀ : ℂ) h1.symm
      · have hmem_half : c.run t ∈ half := hc_int ⟨ht0, ht1⟩
        exact Set.disjoint_left.1 (disjoint_half_sideShore s) hmem_half
          (hct.symm ▸ subset_closure ⟨x₀, hx₀_ray, rfl⟩)
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hc_simp hc_chord.1 hc_chord.2.1 hc_chord.2.2 hx₀_miss
  have hps : p.side = s := by
    have hmem_ray : realPt x₀ ∈ p.side.physicalRay := hp.1.2.2.2.2.2.1 hp.2.1
    obtain ⟨y, hy, hyx⟩ := hmem_ray
    have hxy : y = x₀ := by exact_mod_cast OnePoint.coe_injective hyx
    rw [hxy] at hy
    cases hs : p.side <;> cases s <;> simp_all [x₀, Side.sign, Side.ray]
    all_goals linarith
  obtain ⟨hf_c, hl_c⟩ := N5_3.side_contacts hp.1 hps
  have hnot_Ioo : ∀ t ∈ N5_3.sideContacts s c, t ∉ Ioo (0 : ℝ) 1 := fun t ht hIoo =>
    Set.disjoint_left.1 (disjoint_half_sideShore s) (hc_int hIoo) ht.2
  have hf0 : p.first = 0 := by
    rcases hp.1.1.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      exact hnot_Ioo p.first hf_c ⟨hpos, hp.1.2.1.trans_le hp.1.2.2.1⟩
  have hl1 : p.last = 1 := by
    rcases hp.1.2.2.1.eq_or_lt with h1 | hlt
    · exact h1
    · exfalso
      exact hnot_Ioo p.last hl_c ⟨hp.1.1.trans_lt hp.1.2.1, hlt⟩
  exact ⟨p, hp.1, hps, hf0, hl1⟩

/-! ### Existence of a separated rational cut `(q₁, q₂)` for a pasted pair -/

/-- A separated rational cut pair `(q₁, q₂)` for `(a₀, b₀)`: both cuts lie in `Ioo 0 1`,
`a₀[q₁, 1]` misses `b₀[0, q₂]`, and `b₀(q₂)` lies strictly off `a₀.trace`. -/
def GoodRatCut (a₀ b₀ : Curve) (q₁ q₂ : ℚ) : Prop :=
  (q₁ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (q₂ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
  Disjoint (a₀.run '' Icc (q₁ : ℝ) 1) (b₀.run '' Icc 0 (q₂ : ℝ)) ∧
  b₀.run q₂ ∉ a₀.trace

theorem exists_good_rat_cut_of_pasted {a₀ b₀ : Curve} {e : Side} {p : Pocket}
    (ha_simp : a₀.Simple) (ha_chord : halfChord a₀) (ha_int : MapsTo a₀.run (Ioo 0 1) half)
    (hb_simp : b₀.Simple) (hb_chord : halfChord b₀) (hb_int : MapsTo b₀.run (Ioo 0 1) half)
    (hp : p.ofChord a₀) (hpe : p.side = e) (hp0 : p.first = 0) (hp1 : p.last = 1)
    (hfol : p.follows b₀)
    (hbr_simp : (p.branch b₀).Simple) (hbr_chord : halfChord (p.branch b₀))
    (hbr_noInt : noRealInterval (p.branch b₀) e.opp) :
    ∃ q : ℚ × ℚ, GoodRatCut a₀ b₀ q.1 q.2 := by
  have hsc := hp.2.2.2.2.1.1
  have hbank : bank p.chart e.opp = a₀.openTrace := by
    have hb := hp.2.2.2.2.2.2.2.1
    rw [hpe, Pocket.arc, hp0, hp1, N1_1.part_zero_one] at hb
    exact hb
  have hentry : p.entry = pt 0 := by show p.chart (pt 0) = pt 0; rw [hsc.2.1, hp0]; exact ha_chord.1
  have hexit : p.exit = pole := by show p.chart pole = pole; rw [hsc.2.2, hp1]; exact ha_chord.2.1
  have hbetw : b₀.between p.entry p.exit = b₀ := by
    unfold Curve.between
    rw [hentry, hexit]
    have hft0 : b₀.firstTime {pt 0} = 0 := by
      unfold Curve.firstTime
      exact le_antisymm (csInf_le ⟨0, fun s hs => hs.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1)⟩ (Or.inr ⟨unitInterval.zero_mem, hb_chord.1⟩))
        (le_csInf ⟨0, Or.inr ⟨unitInterval.zero_mem, hb_chord.1⟩⟩ fun s hs => hs.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1))
    have hft1 : b₀.firstTime {pole} = 1 := by
      unfold Curve.firstTime
      refine le_antisymm (csInf_le ⟨0, fun s hs => hs.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1)⟩ (Or.inl rfl))
        (le_csInf ⟨1, Or.inl rfl⟩ fun s hs => hs.elim (fun h => h.ge) fun h =>
          (hb_simp h.1 unitInterval.one_mem (h.2.trans hb_chord.2.1.symm)).ge)
    rw [hft0, hft1, N1_1.part_zero_one]
  -- Choose `q₁ = 1 / 2`. Since `a₀[1/2, 1]` is compact and does not contain `pt 0 = b₀.run 0`,
  -- by continuity of `b₀.run` there exists `δ ∈ Ioo 0 1` such that `b₀[0, δ]` is disjoint from `a₀[1/2, 1]`.
  let q₁ : ℚ := 1 / 2
  have hq₁ : (q₁ : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [q₁]
  have hK_closed : IsClosed (a₀.run '' Icc (q₁ : ℝ) 1) :=
    (isCompact_Icc.image (N17_2Window.continuous_run a₀)).isClosed
  have h0_not_in : b₀.run 0 ∉ a₀.run '' Icc (q₁ : ℝ) 1 := by
    rintro ⟨u, hu, hu0⟩
    have heq : a₀.run u = a₀.run 0 := hu0.trans (hb_chord.1.trans ha_chord.1.symm)
    have hu0' : u = 0 := ha_simp ⟨hq₁.1.le.trans hu.1, hu.2⟩ unitInterval.zero_mem heq
    linarith [hu.1, hq₁.1]
  have hopen_pre : IsOpen (b₀.run ⁻¹' (a₀.run '' Icc (q₁ : ℝ) 1)ᶜ) :=
    hK_closed.isOpen_compl.preimage (N17_2Window.continuous_run b₀)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.1 hopen_pre 0 h0_not_in
  let δ' := min (δ / 2) (1 / 2 : ℝ)
  have hδ' : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'_lt1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdisj_δ' : Disjoint (a₀.run '' Icc (q₁ : ℝ) 1) (b₀.run '' Icc 0 δ') := by
    rw [Set.disjoint_left]
    rintro _ h1 ⟨t, ht, rfl⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    exact hδ_ball ht_ball h1
  -- Find a rational `q₂ ∈ Ioo 0 δ'` with `b₀.run q₂ ∉ a₀.trace` (by `noRealInterval (p.branch b₀) e.opp`).
  have hex_r : ∃ r ∈ Ioo (0 : ℝ) δ', b₀.run r ∉ a₀.trace := by
    by_contra hall
    push_neg at hall
    -- Then `b₀ '' Ioo 0 δ' ⊆ a₀.trace`, and since `b₀` is interior on `Ioo 0 1`, `b₀ '' Ioo 0 δ' ⊆ a₀.openTrace = bank p.chart e.opp`.
    -- Pulling back by `p.chart⁻¹` gives a nondegenerate open interval inside `(p.branch b₀).realTrace ∩ e.opp.ray`,
    -- contradicting `hbr_noInt`!
    have hinv_cont : ContinuousOn (InverseOn p.chart (closure half)) (p.chart '' closure half) :=
      N14_1.continuousOn_inverseOn isClosed_closure.isCompact hsc.1.2 hp.2.2.2.2.1.2
    have hbr_eq : p.branch b₀ = b₀.map (InverseOn p.chart (closure half)) := by
      unfold Pocket.branch; rw [hbetw]
    have hsub_img : b₀.trace ⊆ p.chart '' closure half := by
      have h1 : b₀.trace ⊆ closure (onSphere p.dom) := hbetw ▸ hfol.2
      have h2 : closure (onSphere p.dom) ⊆ p.chart '' closure half :=
        closure_minimal (by rw [← hsc.1.1.2.2.1.image_eq]; exact image_mono subset_closure)
          ((isClosed_closure.isCompact.image_of_continuousOn hsc.1.2).isClosed)
      exact h1.trans h2
    have hbr_trace : (p.branch b₀).trace = InverseOn p.chart (closure half) '' b₀.trace := by
      rw [hbr_eq]
      have hK_cpt : IsCompact (p.chart '' closure half) :=
        isClosed_closure.isCompact.image_of_continuousOn hsc.1.2
      rw [N17_2Chart.map_eq hK_cpt hsub_img hinv_cont, N19_2.trace_ofRaw]
      ext q
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨b₀.rep u, N17_2Chart.rep_mem_trace b₀ u, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rw [N19_2.trace_eq_range] at hw
        obtain ⟨u, rfl⟩ := hw
        exact ⟨u, rfl⟩
    have hsub_open : ∀ r ∈ Ioo (0 : ℝ) δ', b₀.run r ∈ bank p.chart e.opp := fun r hr => by
      rw [hbank]
      obtain ⟨s, hs, hrs⟩ := hall r hr
      have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hδ'_lt1⟩
      have hne0 : b₀.run r ≠ pt 0 := by
        rw [← hb_chord.1]; exact hb_simp.ne ⟨hr01.1.le, hr01.2.le⟩ unitInterval.zero_mem hr01.1.ne'
      have hne1 : b₀.run r ≠ pole := by
        rw [← hb_chord.2.1]; exact hb_simp.ne ⟨hr01.1.le, hr01.2.le⟩ unitInterval.one_mem hr01.2.ne
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h0 => hne0 (hrs.symm.trans (h0 ▸ ha_chord.1))
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1 => hne1 (hrs.symm.trans (h1 ▸ ha_chord.2.1))
      exact ⟨s, ⟨hs0, hs1⟩, hrs⟩
    let φ : ℝ → ℝ := fun r => (value (InverseOn p.chart (closure half) (b₀.run r))).re
    have hφ_mem : ∀ r ∈ Ioo (0 : ℝ) δ', φ r ∈ e.opp.ray ∧
        realPt (φ r) = InverseOn p.chart (closure half) (b₀.run r) := fun r hr => by
      obtain ⟨z, hz, hze⟩ := hsub_open r hr
      obtain ⟨x, hx, rfl⟩ := hz
      have hinv_eq : InverseOn p.chart (closure half) (b₀.run r) = realPt x := by
        rw [← hze]
        exact N6_6Branch.inverse_at hp (N5_3.shore_subset e.opp (subset_closure ⟨x, hx, rfl⟩))
      refine ⟨?_, ?_⟩
      · change (value (InverseOn p.chart (closure half) (b₀.run r))).re ∈ e.opp.ray
        rw [hinv_eq]
        have hv : value (realPt x) = (x : ℂ) := by
          change value (pt (x : ℂ)) = (x : ℂ)
          exact SphereRiemann.value_pt (x : ℂ)
        rw [hv, Complex.ofReal_re]
        exact hx
      · have hv : value (realPt x) = (x : ℂ) := by
          change value (pt (x : ℂ)) = (x : ℂ)
          exact SphereRiemann.value_pt (x : ℂ)
        change realPt (value (InverseOn p.chart (closure half) (b₀.run r))).re =
          InverseOn p.chart (closure half) (b₀.run r)
        rw [hinv_eq, hv, Complex.ofReal_re]
    have hφ_cont : ContinuousOn φ (Ioo 0 δ') := by
      have hc1 : ContinuousOn (fun r => InverseOn p.chart (closure half) (b₀.run r)) (Ioo 0 δ') :=
        hinv_cont.comp (N17_2Window.continuous_run b₀).continuousOn fun r _ =>
          hsub_img (N9_8.run_mem_trace b₀ r)
      intro r hr
      have hne_pole : InverseOn p.chart (closure half) (b₀.run r) ≠ pole := by
        rw [← (hφ_mem r hr).2]; exact OnePoint.coe_ne_infty _
      have hcv : ContinuousAt value (InverseOn p.chart (closure half) (b₀.run r)) := by
        rw [← N74_1Full.pt_value hne_pole]; exact SphereRiemann.continuousAt_value _
      exact (Complex.continuous_re.continuousAt.comp hcv).tendsto.comp (hc1.continuousWithinAt hr)
    let r₁ := δ' / 3
    let r₂ := 2 * δ' / 3
    have hr₁ : r₁ ∈ Ioo (0 : ℝ) δ' := ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
    have hr₂ : r₂ ∈ Ioo (0 : ℝ) δ' := ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩
    have hφ_ne : φ r₁ ≠ φ r₂ := by
      intro heq
      have h1 := (hφ_mem r₁ hr₁).2
      have h2 := (hφ_mem r₂ hr₂).2
      rw [heq] at h1
      have hinv_eq := h1.symm.trans h2
      have hm1 : b₀.run r₁ ∈ p.chart '' closure half := by
        obtain ⟨z, hz, hze⟩ := hsub_open r₁ hr₁
        exact ⟨z, N5_3.shore_subset e.opp (subset_closure hz), hze⟩
      have hm2 : b₀.run r₂ ∈ p.chart '' closure half := by
        obtain ⟨z, hz, hze⟩ := hsub_open r₂ hr₂
        exact ⟨z, N5_3.shore_subset e.opp (subset_closure hz), hze⟩
      have hb12 : b₀.run r₁ = b₀.run r₂ := by
        obtain ⟨z₁, hz₁, ez₁⟩ := hm1
        obtain ⟨z₂, hz₂, ez₂⟩ := hm2
        rw [← ez₁, ← ez₂] at hinv_eq ⊢
        rw [N6_6Branch.inverse_at hp hz₁, N6_6Branch.inverse_at hp hz₂] at hinv_eq
        exact congrArg p.chart hinv_eq
      have : r₁ = r₂ := hb_simp ⟨hr₁.1.le, (hr₁.2.trans hδ'_lt1).le⟩
        ⟨hr₂.1.le, (hr₂.2.trans hδ'_lt1).le⟩ hb12
      dsimp [r₁, r₂] at this; linarith
    have hφ_sub : φ '' Ioo 0 δ' ⊆ (p.branch b₀).realTrace ∩ e.opp.ray := by
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨?_, (hφ_mem r hr).1⟩
      change realPt (φ r) ∈ (p.branch b₀).trace
      rw [(hφ_mem r hr).2, hbr_trace]
      exact ⟨b₀.run r, N9_8.run_mem_trace b₀ r, rfl⟩
    have hconn := isPreconnected_Ioo.image φ hφ_cont
    rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
    · have hint := interior_maximal ((Ioo_subset_Icc_self.trans (hconn.Icc_subset ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩)).trans hφ_sub)
        isOpen_Ioo (show (φ r₁ + φ r₂) / 2 ∈ Ioo (φ r₁) (φ r₂) by constructor <;> linarith)
      rw [show interior ((p.branch b₀).realTrace ∩ e.opp.ray) = ∅ from hbr_noInt] at hint
      exact hint
    · have hint := interior_maximal ((Ioo_subset_Icc_self.trans (hconn.Icc_subset ⟨r₂, hr₂, rfl⟩ ⟨r₁, hr₁, rfl⟩)).trans hφ_sub)
        isOpen_Ioo (show (φ r₂ + φ r₁) / 2 ∈ Ioo (φ r₂) (φ r₁) by constructor <;> linarith)
      rw [show interior ((p.branch b₀).realTrace ∩ e.opp.ray) = ∅ from hbr_noInt] at hint
      exact hint
  obtain ⟨r, hr, hbr_off⟩ := hex_r
  -- Since `a₀.trace` is closed and `b₀.run` is continuous, `b₀.run ⁻¹' a₀.traceᶜ` is open around `r`,
  -- so there exists a rational `q₂ ∈ Ioo 0 δ'` with `b₀.run q₂ ∉ a₀.trace`!
  have hopen_off : IsOpen (b₀.run ⁻¹' a₀.traceᶜ) :=
    (N9_8.isClosed_trace a₀).isOpen_compl.preimage (N17_2Window.continuous_run b₀)
  obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.1 hopen_off r hbr_off
  let l := max 0 (r - ε / 2)
  let u := min δ' (r + ε / 2)
  have hlu : l < u := by
    dsimp [l, u]
    rw [max_lt_iff]
    exact ⟨lt_min hδ' (by linarith [hr.1, hε]), lt_min (by linarith [hr.2, hε]) (by linarith [hε])⟩
  obtain ⟨q₂, hql, hqu⟩ := exists_rat_btwn hlu
  have hq₂_Ioo : (q₂ : ℝ) ∈ Ioo (0 : ℝ) δ' :=
    ⟨(le_max_left _ _).trans_lt hql, hqu.trans_le (min_le_left _ _)⟩
  have hq₂_dist : dist (q₂ : ℝ) r < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [(le_max_right _ _).trans_lt hql]
    · linarith [hqu.trans_le (min_le_right _ _)]
  refine ⟨(q₁, q₂), hq₁, ⟨hq₂_Ioo.1, hq₂_Ioo.2.trans hδ'_lt1⟩, ?_, hε_ball hq₂_dist⟩
  exact hdisj_δ'.mono_right (image_mono (Icc_subset_Icc_right hq₂_Ioo.2.le))

end IGBlueprint.Lib.N27_4
