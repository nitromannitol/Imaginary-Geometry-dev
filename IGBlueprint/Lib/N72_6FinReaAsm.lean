import IGBlueprint.Lib.N72_6FinReaDefs
import IGBlueprint.Lib.N72_6FinPtA
import IGBlueprint.Lib.N66_1FinRMix
import IGBlueprint.Lib.N72_3FinOcc

/-!
# Node 72.6, `ReadStep`: the assembly

`readAt_of`: the heights in the cells, for every profile whose banks have their shape and are clear, from `WalkStep`, `CarryStep`, `GenStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N66_1Fin (Clk cell_clk ray_abs ray_mem ray_open heights_of)
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N62_8Fin (bv_mono)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell}

theorem real_cl (y : ℝ) : realPt y ∈ closure half := N7_3Fin.realPt_mem y

/-- The band of the cone as a band of 50.2. -/
theorem cell_gst (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : N50_2Fin.Gst Z (p.lift x) C d.f := by
  obtain ⟨⟨-, hs, -⟩, hfin, ⟨hord, -, hcl, hhalf⟩, -⟩ := h
  have h0 : ∀ s, (Z s).run 0 = pt 0 := fun s => (hord.1 s).2.1.trans hfin
  have h1 : ∀ s, (Z s).run 1 = pole := fun s => (hord.1 s).2.2.trans hs
  refine ⟨hord, fun s => ⟨(hord.1 s).1, h0 s, fun z hz => hcl (Or.inr ?_), fun t ht e => ?_⟩, h1, hC, hhalf C hC, hf⟩
  · cases s
    · exact Or.inl hz
    · exact Or.inr hz
  · exact ht.2.ne ((hord.1 s).1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (h1 s).symm))

/-- **Countably many pieces are enough.** -/
theorem cover_times {A : ℝ → Prop} {E₀ : Set ℝ} (hE₀ : E₀.Countable)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ E₀ → ∃ l r : ℝ, l < t ∧ t < r ∧ ∃ E : Set ℝ, E.Countable ∧ ∀ v ∈ Ioo l r, v ∉ E → A v) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ E → A t := by
  have h1 : ∀ q : ℚ × ℚ, ∃ E : Set ℝ, E.Countable ∧ ((∃ E' : Set ℝ, E'.Countable ∧ ∀ v ∈ Ioo (q.1 : ℝ) q.2, v ∉ E' → A v) → ∀ v ∈ Ioo (q.1 : ℝ) q.2, v ∉ E → A v) := fun q => by
    by_cases hq : ∃ E' : Set ℝ, E'.Countable ∧ ∀ v ∈ Ioo (q.1 : ℝ) q.2, v ∉ E' → A v
    · obtain ⟨E', h2, h3⟩ := hq; exact ⟨E', h2, fun _ => h3⟩
    · exact ⟨∅, countable_empty, fun h => absurd h hq⟩
  choose F hF hFA using h1
  refine ⟨E₀ ∪ ⋃ q, F q, hE₀.union (countable_iUnion hF), fun t ht hn => ?_⟩
  obtain ⟨l, r, hl, hr, E, hE, hA⟩ := h t ht fun h => hn (Or.inl h)
  obtain ⟨a, ha⟩ := exists_rat_btwn hl
  obtain ⟨b, hb⟩ := exists_rat_btwn hr
  exact hFA (a, b) ⟨E, hE, fun v hv hvE => hA v ⟨ha.1.trans hv.1, hv.2.trans hb.2⟩ hvE⟩ t ⟨ha.2, hb.1⟩ fun h => hn (Or.inr (mem_iUnion.2 ⟨_, h⟩))

/-- A point of the closed half-plane, not one of the two ends, is in the half-plane or goes to the circle. -/
theorem dich {z : Sph} (hz : z ∈ closure half) (h0 : z ≠ pt 0) : z ∈ half ∨ coneProjection z ∈ frontier disc := by
  rcases em (z ∈ half) with h | h
  · exact Or.inl h
  · right
    have h1 : z ∈ frontier half := ⟨hz, by rwa [N1_1.isOpen_half.interior_eq]⟩
    rw [N72_5Fin.frontier_disc_eq]
    by_cases hp : z = pole
    · refine ⟨1, by simp, ?_⟩
      rw [hp, N72_3Fin.cone_eq]
      unfold coverDisk
      rw [ite_eq_right (by exact OnePoint.infty_ne_coe _)]
      congr 1
      show (1 : ℂ) = cis _ * Complex.exp (coverTurn 0)
      simp [coverTurn, cis]
    · obtain ⟨y, rfl⟩ := (N66_1Fin.front_real hp).1 h1
      have hy : (y : ℂ) ≠ 0 := fun e => h0 (by show pt ((y : ℝ) : ℂ) = _; rw [e])
      refine ⟨_, ?_, (cone_pt hy).symm⟩
      rw [mem_sphere_zero_iff_norm, Complex.norm_exp]
      have : (coverTurn (y : ℂ)).re = 0 := by simp [coverTurn, Complex.div_re]
      rw [this, Real.exp_zero]

/-- A point of the half-plane goes to the open disc. -/
theorem half_disc {z : Sph} (hz : z ∈ half) : coneProjection z ∉ frontier disc := by
  obtain ⟨v, hv, rfl⟩ := hz
  rw [cone_pt (ne0 hv), N72_5Fin.frontier_disc_eq]
  rintro ⟨w, hw, e⟩
  rw [OnePoint.coe_injective e, mem_sphere_zero_iff_norm, Complex.norm_exp, Real.exp_eq_one_iff] at hw
  have h2 : (coverTurn v).re = -(v.im / Complex.normSq v) := by simp [coverTurn, Complex.div_re, neg_div]
  have h3 : 0 < v.im / Complex.normSq v := div_pos hv (Complex.normSq_pos.2 (ne0 hv))
  linarith

/-- **The points of one side which are not traced.** -/
theorem side_val (h : shape p x Z) (hC : C ∈ Z.disks) (hd : Cell p Z C d) (s : Side) {E : Set ℝ} (hE : E.Countable)
    (hv : ∀ y ∈ s.ray, ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ E → (Z s).run t = d.f (realPt y) →
      (d.f (realPt y) ∈ half → ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K)) ∧
      (d.f (realPt y) ∉ half → y ∉ ConeProfile.cellGenuine d → ∃ v, ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) v)) :
    ∃ F : Set ℝ, F.Countable ∧ ∀ y ∈ s.ray, y ∉ F → y ∉ ConeProfile.cellGenuine d →
      ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K) := by
  have G := cell_gst h hC hd.fits
  obtain ⟨φ, Q⟩ := cell_clk G s
  have hF : {y ∈ s.ray | φ |y| ∈ E}.Countable := by
    refine MapsTo.countable_of_injOn (f := fun x => φ |x|) (t := E) (fun x hx => hx.2) (fun x hx y hy h => ?_) hE
    have h1 := Q.mono.injOn (ray_mem hx.1) (ray_mem hy.1) h
    rw [← ray_abs hx.1, ← ray_abs hy.1] at h1
    cases s <;> simp only [Side.sign] at h1 <;> linarith
  refine ⟨_, hF, fun y hy hyF hg => ?_⟩
  have hT : ∀ y ∈ s.ray, φ |y| ∈ Ioo (0 : ℝ) 1 := fun y hy => Q.mem _ (ray_mem hy)
  obtain ⟨a1, a2⟩ := hv y hy _ (hT y hy) (fun h => hyF ⟨hy, h⟩) (Q.at_ hy)
  by_cases hh : d.f (realPt y) ∈ half
  · exact a1 hh
  · obtain ⟨v, r, hr, b1⟩ := a2 hh hg
    -- near points over the half-plane
    have h2 : ∃ᶠ z in 𝓝 y, coneProjection (d.f (realPt z)) ∉ frontier disc := fun h => hg (mem_interior_iff_mem_nhds.2 (h.mono fun z hz => not_not.1 hz))
    have hopen : IsOpen {z ∈ s.ray ∩ Ioo (y - r) (y + r) | d.f (realPt z) ∈ half} := by
      have hc : ContinuousOn (fun z : ℝ => d.f (realPt z)) (s.ray ∩ Ioo (y - r) (y + r)) :=
        (hd.fits.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun z => real_cl z).continuousOn
      exact hc.isOpen_inter_preimage ((ray_open s).inter isOpen_Ioo) N1_1.isOpen_half
    have hne : ({z ∈ s.ray ∩ Ioo (y - r) (y + r) | d.f (realPt z) ∈ half}).Nonempty := by
      obtain ⟨z, hz1, hz2⟩ := (h2.and_eventually (inter_mem ((ray_open s).mem_nhds hy) (Ioo_mem_nhds (by linarith) (by linarith)) :
        ∀ᶠ z in 𝓝 y, z ∈ s.ray ∩ Ioo (y - r) (y + r))).exists
      refine ⟨z, hz2, (dich ?_ ?_).resolve_right hz1⟩
      · rw [← Q.at_ hz2.1]; exact (G.arc s).half ⟨_, Ioo_subset_Icc_self (hT z hz2.1), rfl⟩
      · rw [← Q.at_ hz2.1, ← (G.arc s).zero]
        exact fun e => (hT z hz2.1).1.ne' ((G.arc s).simple (Ioo_subset_Icc_self (hT z hz2.1)) ⟨le_rfl, zero_le_one⟩ e)
    obtain ⟨z, ⟨⟨hz1, hz2⟩, hz3⟩, hz4⟩ : ({z ∈ s.ray ∩ Ioo (y - r) (y + r) | d.f (realPt z) ∈ half} \ {y ∈ s.ray | φ |y| ∈ E}).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hn
      exact (hopen.measure_pos volume hne).ne' ((hF.mono hn).measure_zero volume)
    obtain ⟨q, hq, b2⟩ := (hv z hz1 _ (hT z hz1) (fun h => hz4 ⟨hz1, h⟩) (Q.at_ hz1)).1 hz3
    have h5 : v = -s.sign * lam p.K :=
      N59_2Fin.boundaryValue_unique (I := Ioo (y - r) (y + r) ∩ Ioo (z - q) (z + q)) (isOpen_Ioo.inter isOpen_Ioo) ⟨z, hz2, by linarith, by linarith⟩
        (bv_mono b1 inter_subset_left) (bv_mono b2 inter_subset_right)
    exact ⟨r, hr, by rwa [← h5]⟩

/-- **The heights in the cells of one profile.** -/
theorem readAt_of (hW : WalkStep) (hK : CarryStep) (hG : GenStep) (hp : p.good) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hQ : ClearAt p) : ReadAt p := by
  filter_upwards [hS, hQ _ (hW p.K hp.1), hG p hp] with x h1 h2 h3 C hC d hd
  have hside : ∀ s : Side, ∃ F : Set ℝ, F.Countable ∧ ∀ y ∈ s.ray, y ∉ F → y ∉ ConeProfile.cellGenuine d →
      ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K) := fun s => by
    obtain ⟨E₀, hE₀, h4⟩ := h2 s
    obtain ⟨E, hE, h5⟩ := cover_times (A := fun t => ∀ y ∈ s.ray, (banks p x s).run t = d.f (realPt y) →
      (d.f (realPt y) ∈ half → ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K)) ∧
      (d.f (realPt y) ∉ half → y ∉ ConeProfile.cellGenuine d → ∃ v, ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) v)) hE₀ fun t ht hn => by
        obtain ⟨l, hl, r, hr, hc⟩ := h4 t ht hn
        obtain ⟨E, hE, h6⟩ := hK p hp x _ h1 s l r hl.1 (hl.2.trans hr.1) hr.2 hc
        exact ⟨l, r, hl.2, hr.1, E, hE, fun v hv hvE y hy e => h6 C hC d hd y hy v hv hvE e⟩
    exact side_val h1 hC hd s hE fun y hy t ht htE e => h5 t ht htE y hy e
  choose F hF hval using hside
  have hone : {y : ℝ | d.f (realPt y) = pole}.Countable := by
    refine Set.Subsingleton.countable fun y hy z hz => ?_
    have := hd.fits.1.2 (real_cl y) (real_cl z) (hy.trans hz.symm)
    exact Complex.ofReal_injective (OnePoint.coe_injective this)
  refine heights_of (b := d.b) (E := (⋃ s, F s) ∪ {y : ℝ | d.f (realPt y) = pole}) hd.valid ((countable_iUnion hF).union hone) fun y hyF hy0 hyc => ?_
  by_cases hg : y ∈ ConeProfile.cellGenuine d
  · have hnp : d.f (realPt y) ≠ pole := fun h => hyF (Or.inr h)
    have h7 : d.f (realPt y) ∈ closure half := by
      rcases N9_3Fin.sign_pos_or hy0 with ⟨s, hs⟩
      obtain ⟨φ, Q⟩ := cell_clk (cell_gst h1 hC hd.fits) s
      have hs' : y ∈ s.ray := hs
      rw [← Q.at_ hs']; exact ((cell_gst h1 hC hd.fits).arc s).half ⟨_, Ioo_subset_Icc_self (Q.mem _ (ray_mem hs')), rfl⟩
    have h8 : d.f (realPt y) ∈ frontier half := ⟨h7, fun h => half_disc (interior_subset h) (interior_subset (s := {y : ℝ | coneProjection (d.f (realPt y)) ∈ frontier disc}) hg)⟩
    obtain ⟨t, ht⟩ := (N66_1Fin.front_real hnp).1 h8
    have hm : ¬p.realMark t := fun h => hyc (hd.marks y hg t ht.symm h)
    rw [hd.genuine y hg t ht.symm hm]
    exact h3 _ h1 C hC d hd.fits hd.ground y hg t ht.symm hm (hd.rim y hg t ht.symm)
  · obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or hy0
    rw [(hd.gap s y hs hyc hg).1]
    exact hval s y hs (fun h => hyF (Or.inl (mem_iUnion.2 ⟨s, h⟩))) hg

/-- **`ReadStep` from the pieces.** -/
theorem readStep_of_clear (hW : WalkStep) (hK : CarryStep) (hG : GenStep) (hS : ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, shape p x (banks p x))
    (hQ : ∀ p, Fit p → ClearAt p) : ReadStep := fun p hp => readAt_of hW hK hG hp.1 (hS p hp) (hQ p hp)

end IGBlueprint.Lib.N72_6Fin
