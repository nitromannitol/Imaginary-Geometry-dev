import IGBlueprint.Lib.N27_3FinRead
import IGBlueprint.Lib.N27_1FinTps
import IGBlueprint.Lib.N25_6FinNest

/-!
# Node 27.3: codes of arcs

`cod p τ D`: the rational balls which a path meets after the time `τ` before it leaves the open set `D`.
`raw_code`: such a code depends only on the curve, not on its speed. `clock_of`: a ray seen from a stopped
time reaches the inner edge of a nest before its exit, inside the closed inner cap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)
open IGBlueprint.Lib.N24_3Fin (F mapOf)
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N25_6Fin (fold)

/-- Codes of arcs. -/
abbrev Cd := ℚ × ℚ × ℚ → Prop

/-- The rational balls met by the path after `τ` before it leaves `D`. -/
def cod (p : ℝ → ℂ) (τ : ℝ) (D : Set ℂ) : Cd := fun c => ∃ t, τ ≤ t ∧ p t ∈ rb c ∧ ∀ s ∈ Icc τ t, p s ∈ D

attribute [local instance] sphMetric in
/-- The code depends only on the curve. -/
theorem raw_code {p q : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw q) {B D : Set Sph} (hB : IsOpen B)
    (hD : IsOpen D) {t : unitInterval} (ht : p t ∈ B) (hp : ∀ s ≤ t, p s ∈ D) :
    ∃ t, q t ∈ B ∧ ∀ s ≤ t, q s ∈ D := by
  have hm : matchCost p q = 0 := N24_5.matchCost_zero_of_eq h
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 hB _ ht
  have hC : IsCompact (p '' Iic t) := isClosed_Iic.isCompact.image p.continuous
  obtain ⟨ε₂, hε₂, h2⟩ := hC.exists_thickening_subset_open hD (by rintro _ ⟨s, hs, rfl⟩; exact hp s hs)
  obtain ⟨e, he⟩ := exists_mc_lt (show matchCost p q < min ε₁ ε₂ by rw [hm]; positivity)
  have hd : ∀ u, dist (q (e u)) (p u) < min ε₁ ε₂ := fun u => by
    rw [dist_comm]
    exact ((dist_le_sdist _ _).trans (le_mc p q e u)).trans_lt he
  refine ⟨e t, h1 ((hd t).trans_le (min_le_left _ _)), fun s hs => ?_⟩
  have h3 := hd (e.symm s)
  rw [e.apply_symm_apply] at h3
  refine h2 (Metric.mem_thickening_iff.2 ⟨_, ⟨e.symm s, ?_, rfl⟩, h3.trans_le (min_le_right _ _)⟩)
  show e.symm s ≤ t
  rw [OrderIso.symm_apply_le]; exact hs

/-- A chart of the half-plane with its value at the origin. -/
def lift0 (f : ℂ → ℂ) (w₀ : ℂ) (z : ℂ) : ℂ := open Classical in if 0 < z.im then f z else w₀

theorem lift0_up {f : ℂ → ℂ} {w₀ z : ℂ} (hz : 0 < z.im) : lift0 f w₀ z = f z := ite_eq_left hz

theorem lift0_zero {f : ℂ → ℂ} {w₀ : ℂ} : lift0 f w₀ 0 = w₀ := ite_eq_right (by simp)

/-- The points which are seen in an open set. -/
theorem exists_seen {A₀ : Set ℂ} (hA₀ : IsOpen A₀) (hA₀' : A₀ ⊆ H) {f : ℂ → ℂ} {w₀ : ℂ} (hf : ContinuousOn f A₀)
    (h0 : Tendsto f (𝓝[A₀] 0) (𝓝 w₀)) {O : Set ℂ}
    (hO : IsOpen O) : ∃ S : Set Sph, IsOpen S ∧ ∀ z : ℂ, (z = 0 ∨ z ∈ A₀) → (pt z ∈ S ↔ lift0 f w₀ z ∈ O) := by
  set A : Set ℂ := A₀ ∩ f ⁻¹' O with hA
  have hAo : IsOpen A := hf.isOpen_inter_preimage hA₀ hO
  by_cases hw : w₀ ∈ O
  · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (h0 (hO.mem_nhds hw))
    refine ⟨pt '' (A ∪ ball 0 ε), OnePoint.isOpenEmbedding_coe.isOpenMap _ (hAo.union isOpen_ball), ?_⟩
    rintro z hz
    have hinj : pt z ∈ pt '' (A ∪ ball 0 ε) ↔ z ∈ A ∪ ball 0 ε := OnePoint.coe_injective.mem_set_image
    rw [hinj]
    rcases hz with rfl | hz
    · rw [lift0_zero]
      exact ⟨fun _ => hw, fun _ => Or.inr (mem_ball_self hε)⟩
    · rw [lift0_up (hA₀' hz)]
      constructor
      · rintro (h1 | h1)
        exacts [h1.2, hb ⟨h1, hz⟩]
      · exact fun h1 => Or.inl ⟨hz, h1⟩
  · refine ⟨pt '' A, OnePoint.isOpenEmbedding_coe.isOpenMap _ hAo, fun z hz => ?_⟩
    have hinj : pt z ∈ pt '' A ↔ z ∈ A := OnePoint.coe_injective.mem_set_image
    rw [hinj]
    rcases hz with rfl | hz
    · rw [lift0_zero]
      refine ⟨fun h1 => ?_, fun h1 => absurd h1 hw⟩
      have : (0 : ℝ) < (0 : ℂ).im := hA₀' h1.1
      simp at this
    · rw [lift0_up (hA₀' hz)]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨hz, h1⟩⟩

/-- The values of a curve which stays in a part of the half-plane, or at the origin. -/
def InH (A₀ : Set ℂ) (p : RawCurve) : Prop := ∀ u, ∃ z : ℂ, (z = 0 ∨ z ∈ A₀) ∧ p u = pt z

/-- The code of a curve seen through a chart. -/
def ccod (f : ℂ → ℂ) (w₀ : ℂ) (D : Set ℂ) (c : Curve) : Cd := fun b =>
  ∃ t : unitInterval, lift0 f w₀ (value (c.rep t)) ∈ rb b ∧ ∀ s ≤ t, lift0 f w₀ (value (c.rep s)) ∈ D

theorem inH_congr {A₀ : Set ℂ} {p q : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw q) (hp : InH A₀ p) : InH A₀ q := fun u => by
  have : q u ∈ range p := by
    rw [← N4_1.trace_ofRaw, h, N4_1.trace_ofRaw]; exact mem_range_self u
  obtain ⟨v, hv⟩ := this
  obtain ⟨z, h1, h2⟩ := hp v
  exact ⟨z, h1, by rw [← hv, h2]⟩

/-- **The code of a curve is read from any parametrization.** -/
theorem ccod_raw {A₀ : Set ℂ} (hA₀ : IsOpen A₀) (hA₀' : A₀ ⊆ H) {f : ℂ → ℂ} {w₀ : ℂ} (hf : ContinuousOn f A₀)
    (h0 : Tendsto f (𝓝[A₀] 0) (𝓝 w₀)) {D : Set ℂ}
    (hD : IsOpen D) {p : RawCurve} (hp : InH A₀ p) : ccod f w₀ D (Curve.ofRaw p) = fun b =>
      ∃ t : unitInterval, lift0 f w₀ (value (p t)) ∈ rb b ∧ ∀ s ≤ t, lift0 f w₀ (value (p s)) ∈ D := by
  have hr : Curve.ofRaw (Curve.ofRaw p).rep = Curve.ofRaw p := N1_2.ofRaw_rep (N4_3Rep.hasRep _)
  have hq : InH A₀ (Curve.ofRaw p).rep := inH_congr hr.symm hp
  obtain ⟨S, hS, hS'⟩ := exists_seen hA₀ hA₀' hf h0 hD
  have key : ∀ {q : RawCurve}, InH A₀ q → ∀ {O : Set ℂ} {S : Set Sph},
      (∀ z : ℂ, (z = 0 ∨ z ∈ A₀) → (pt z ∈ S ↔ lift0 f w₀ z ∈ O)) → ∀ u,
      (q u ∈ S ↔ lift0 f w₀ (value (q u)) ∈ O) := fun {q} hq {O S} hh u => by
    obtain ⟨z, h1, h2⟩ := hq u
    rw [h2]; exact hh z h1
  funext b
  obtain ⟨B, hB, hB'⟩ := exists_seen hA₀ hA₀' hf h0 (isOpen_ball : IsOpen (rb b))
  refine propext ⟨?_, ?_⟩
  · rintro ⟨t, ht, hs⟩
    obtain ⟨t', h1, h2⟩ := raw_code hr hB hS ((key hq hB' t).2 ht) fun s hst => (key hq hS' s).2 (hs s hst)
    exact ⟨t', (key hp hB' t').1 h1, fun s hst => (key hp hS' s).1 (h2 s hst)⟩
  · rintro ⟨t, ht, hs⟩
    obtain ⟨t', h1, h2⟩ := raw_code hr.symm hB hS ((key hp hB' t).2 ht) fun s hst => (key hp hS' s).2 (hs s hst)
    exact ⟨t', (key hq hB' t').1 h1, fun s hst => (key hq hS' s).1 (h2 s hst)⟩

theorem isCompact_trace (c : Curve) : IsCompact c.trace := by
  rw [N4_1.trace_eq_range]; exact isCompact_range c.rep.continuous

/-- A closed cap without its edge is relatively open in the closed half-plane. -/
theorem cap_rel_open {A : Cap} (hA : A.valid) : ∃ W : Set ℂ, IsOpen W ∧
    (∀ z ∈ clos A, pt z ∉ A.edge.trace → z ∈ W) ∧ ∀ z ∈ W, 0 ≤ z.im → z ∈ clos A ∧ pt z ∉ A.edge.trace := by
  have hE : IsClosed (pt ⁻¹' A.edge.trace) :=
    (N27_3Fin.isCompact_trace A.edge).isClosed.preimage OnePoint.continuous_coe
  refine ⟨interior {v | fold v ∈ clos A} ∩ {v | pt (fold v) ∉ A.edge.trace}, isOpen_interior.inter
    ((hE.preimage N25_6Fin.continuous_fold).isOpen_compl), fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · have h0 : fold z = z := N25_6Fin.fold_of_nonneg (N25_6Fin.clos_im hA hz)
    exact ⟨mem_interior_iff_mem_nhds.2 (N25_6Fin.fold_nhds hA hz hz'), by show pt (fold z) ∉ _; rw [h0]; exact hz'⟩
  · have h0 : fold z = z := N25_6Fin.fold_of_nonneg hz'
    have h1 : z ∈ {v | fold v ∈ clos A} := interior_subset hz.1
    replace h1 : fold z ∈ clos A := h1
    have h2 : pt (fold z) ∉ A.edge.trace := hz.2
    rw [h0] at h1 h2
    exact ⟨h1, h2⟩

/-- **The inner edge is reached before the exit.** -/
theorem clock_of {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ < T) {o : Opening} (hz : 0 < o.z.im)
    (ho : o.a.w = -e.U τ) {N : Nest} (hN : N.valid) {V : Window} (hT : e.η T ∉ points V)
    (hmap : MapsTo (fun z => F (e.trace τ) (o.f z)) (closure (points N.outer.inside)) (points V)) :
    0 < o.exitClock N (e.inward τ) ∧ τ + o.exitClock N (e.inward τ) < T ∧
      pt (o.inv ((e.inward τ).tip (o.exitClock N (e.inward τ)))) ∈ N.inner.edge.trace ∧
      ∀ t ≤ o.exitClock N (e.inward τ), (e.inward τ).tip t ≠ o.poleImage ∧
        o.inv ((e.inward τ).tip t) ∈ clos N.inner := by
  set r := e.inward τ with hr
  set A := N.inner with hA
  have hAv : A.valid := hN.1
  set b : ℝ := T - τ with hb
  have hb0 : 0 < b := sub_pos.2 hτ
  have hle : ∀ t : ℝ≥0, (t : ℝ) ≤ b → τ + t ≤ T := fun t ht => by rw [hb] at ht; linarith
  have hcont : ContinuousOn r.tip (Icc 0 b.toNNReal) :=
    ((hg.2.2.2 τ hτ.le).2.2.1).mono fun t ht => hle t ((Real.le_toNNReal_iff_coe_le hb0.le).1 ht.2)
  have h0 : r.tip 0 = o.f 0 := by
    have h1 := N28_1Fin.inward_W0 e τ
    have h2 : radialTip (e.inward τ).W 0 = cis ((e.inward τ).W 0) :=
      N23_1.radialTip_at_zero ((hg.2.2.2 τ hτ.le).2.2.2 0 (by simpa using hτ.le)).1
    show radialTip _ 0 = _
    rw [h2, N24_3Fin.cis_inward, N24_1Fin.f_zero hz, ho]
    simp
  set S := clos A with hS
  have hSc : IsCompact S := N4_1Chain.isCompact_clos hAv
  have hfc : ContinuousOn o.f S := (N24_1Fin.continuousOn_f hz).mono fun z hz' => N25_6Fin.clos_im hAv hz'
  have him : ∀ z ∈ S, 0 ≤ z.im := fun z hz' => N25_6Fin.clos_im hAv hz'
  obtain ⟨W, hW, hW1, hW2⟩ := cap_rel_open hAv
  set E : Set ℂ := pt ⁻¹' A.edge.trace with hE
  have hES : E ⊆ S := N25_6Fin.edge_sub_clos hAv
  have hcl : S \ E ∪ E = S := sdiff_union_of_subset hES
  set p : ℝ → ℂ := fun t => r.tip t.toNNReal with hp
  have hpc : ContinuousOn p (Icc 0 b) := hcont.comp continuous_real_toNNReal.continuousOn
    fun t ht => ⟨zero_le, Real.toNNReal_le_toNNReal ht.2⟩
  have hspec : ∀ t ∈ Icc 0 b, ‖p t‖ ≤ 1 ∧ F (e.trace τ) (p t) = e.η (τ + t) := fun t ht => by
    have h1 := N27_1Fin.inward_tip_spec hg (s := τ) (t := t.toNNReal) (hle _ (by rw [Real.coe_toNNReal _ ht.1]; exact ht.2))
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2.2
    rwa [Real.coe_toNNReal _ ht.1] at h2
  have hopen : IsOpen {v : ℂ | v ≠ o.poleImage ∧ o.inv v ∈ W} := by
    have h1 : ContinuousOn o.inv {v : ℂ | v ≠ o.poleImage} := fun v hv =>
      (N27_1Fin.continuousAt_inv hv).continuousWithinAt
    exact h1.isOpen_inter_preimage isOpen_ne hW
  obtain ⟨Q, hQ, hQE, hQb⟩ := N27_1Fin.leave (O := o.f '' (S \ E)) (E := o.f '' E) hb0 hpc
    (by rw [← image_union, hcl]; exact (hSc.image_of_continuousOn hfc).isClosed) hopen
    (fun t ht h1 => ⟨_, hW2 _ h1.2 (N27_1Fin.im_inv_nonneg hz (hspec t ht).1 h1.1), N24_1Fin.f_inv hz h1.1⟩)
    (by
      rintro _ ⟨z, hz', rfl⟩
      exact ⟨N24_1Fin.f_ne_pole hz (him z hz'.1), by
        show o.inv (o.f z) ∈ W
        rw [N24_1Fin.inv_f hz (him z hz'.1)]; exact hW1 z hz'.1 hz'.2⟩)
    ⟨0, ⟨N25_6Fin.zero_mem_clos hAv, N25_6Fin.zero_not_edge hAv⟩, by
      show o.f 0 = r.tip (0 : ℝ).toNNReal
      rw [Real.toNNReal_zero, h0]⟩
    (by
      rw [← image_union, hcl]
      rintro ⟨z, hz', he⟩
      have h1 : z ∈ closure (points N.outer.inside) := by
        rw [← N25_6Fin.clos_eq_closure]
        exact N25_6Fin.clos_mono hN.2.2.2.2 (N25_6Fin.clos_mono hN.2.2.2.1 hz')
      have h2 := hmap h1
      have h3 := (hspec b ⟨hb0.le, le_rfl⟩).2
      beta_reduce at h2
      rw [he, h3, show τ + b = T by rw [hb]; ring] at h2
      exact hT h2)
  have hclk : o.exitClock N r = Q.toNNReal := by
    refine le_antisymm (csInf_le' ?_) (le_csInf ⟨Q.toNNReal, ?_⟩ fun t ht => ?_)
    · obtain ⟨z, hz', he⟩ := hQE
      show pt (o.inv (r.tip Q.toNNReal)) ∈ A.edge.trace
      rw [show r.tip Q.toNNReal = o.f z from he.symm, N24_1Fin.inv_f hz (him z (hES hz'))]
      exact hz'
    · obtain ⟨z, hz', he⟩ := hQE
      show pt (o.inv (r.tip Q.toNNReal)) ∈ A.edge.trace
      rw [show r.tip Q.toNNReal = o.f z from he.symm, N24_1Fin.inv_f hz (him z (hES hz'))]
      exact hz'
    · by_contra hlt
      have h1 : (t : ℝ) < Q := by
        have := NNReal.coe_lt_coe.2 (not_le.1 hlt)
        rwa [Real.coe_toNNReal _ hQ.1.le] at this
      obtain ⟨z, hz', he⟩ := hQb t ⟨t.coe_nonneg, h1⟩
      have he : o.f z = r.tip t := by rw [he]; show r.tip (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
      change pt (o.inv (r.tip t)) ∈ A.edge.trace at ht
      rw [← he, N24_1Fin.inv_f hz (him z hz'.1)] at ht
      exact hz'.2 ht
  have hval : ∀ t ≤ Q.toNNReal, ∃ z ∈ S, r.tip t = o.f z := fun t ht => by
    have h1 : (t : ℝ) ≤ Q := by
      have := NNReal.coe_le_coe.2 ht
      rwa [Real.coe_toNNReal _ hQ.1.le] at this
    have h2 : p t = r.tip t := by show r.tip (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
    rcases eq_or_lt_of_le h1 with h3 | h3
    · obtain ⟨z, hz', he⟩ := hQE
      exact ⟨z, hES hz', by rw [← h2, he, h3]⟩
    · obtain ⟨z, hz', he⟩ := hQb t ⟨t.coe_nonneg, h3⟩
      exact ⟨z, hz'.1, by rw [← h2, he]⟩
  rw [hclk]
  refine ⟨Real.toNNReal_pos.2 hQ.1, ?_, ?_, fun t ht => ?_⟩
  · rw [Real.coe_toNNReal _ hQ.1.le]
    have h1 := hQ.2
    rw [hb] at h1; linarith
  · obtain ⟨z, hz', he⟩ := hQE
    rw [show r.tip Q.toNNReal = o.f z from he.symm, N24_1Fin.inv_f hz (him z (hES hz'))]
    exact hz'
  · obtain ⟨z, hz', he⟩ := hval t ht
    rw [he, N24_1Fin.inv_f hz (him z hz')]
    exact ⟨N24_1Fin.f_ne_pole hz (him z hz'), hz'⟩

end IGBlueprint.Lib.N27_3Fin
