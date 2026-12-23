import IGBlueprint.Lib.N48_4FinOdr
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N34_5FinPrjGeo
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.LowConcat

/-!
# Node 48.4: the strip path as a curve, and the clause `sectorFrontiers`

`Ck X F χ`: the curve `X` runs along the function `F` in the strictly increasing clock `χ`. `Run.frontiers`: the strip path fills up to both
walls, traverses the two walls in the opposite order, and its image under the exponential map runs from `∞` to `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- The curve `X` runs along `F` in the clock `χ`. -/
structure Ck (X : Curve) (F : ℝ → Sph) (χ : ℝ → ℝ) : Prop where
  cF : ContinuousOn F (Icc 0 1)
  mono : StrictMonoOn χ (Icc 0 1)
  maps : MapsTo χ (Icc 0 1) (Icc 0 1)
  surj : SurjOn χ (Icc 0 1) (Icc 0 1)
  cont : ContinuousOn χ (Icc 0 1)
  zero : χ 0 = 0
  one : χ 1 = 1
  run : ∀ u ∈ Icc (0:ℝ) 1, X.run (χ u) = F u

namespace Ck

variable {X : Curve} {F : ℝ → Sph} {χ : ℝ → ℝ} (h : Ck X F χ)
include h

theorem trace : X.trace = F '' Icc 0 1 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.surj hr
    exact ⟨u, hu, (h.run u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨χ u, h.maps hu, h.run u hu⟩

theorem times (z : Sph) : X.times z = χ '' {u ∈ Icc (0:ℝ) 1 | F u = z} := by
  ext r
  constructor
  · rintro ⟨hr, e⟩
    obtain ⟨u, hu, rfl⟩ := h.surj hr
    exact ⟨u, ⟨hu, (h.run u hu).symm.trans e⟩, rfl⟩
  · rintro ⟨u, ⟨hu, e⟩, rfl⟩
    exact ⟨h.maps hu, (h.run u hu).trans e⟩

theorem first_le {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : X.firstTime {F s} ≤ χ s := by
  refine csInf_le ⟨0, ?_⟩ (.inr ⟨h.maps hs, h.run s hs⟩)
  rintro r (rfl | ⟨hr, -⟩)
  · exact zero_le_one
  · exact hr.1

theorem first_eq {z : Sph} (hz : z ∈ F '' Icc 0 1) : ∃ s ∈ Icc (0:ℝ) 1, F s = z ∧ X.firstTime {z} = χ s ∧
    ∀ r ∈ Icc (0:ℝ) 1, F r = z → s ≤ r := by
  have hK : IsCompact (Icc (0:ℝ) 1 ∩ F ⁻¹' {z}) :=
    isCompact_Icc.of_isClosed_subset (h.cF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u, hu, e⟩ := hz
  obtain ⟨s, hs, hm⟩ := hK.exists_isLeast ⟨u, hu, e⟩
  have hs2 : F s = z := hs.2
  refine ⟨s, hs.1, hs2, le_antisymm (hs2 ▸ h.first_le hs.1) (le_csInf ⟨1, .inl rfl⟩ ?_), fun r hr e => hm ⟨hr, e⟩⟩
  rintro r (rfl | ⟨hr, e⟩)
  · exact (h.maps hs.1).2
  · obtain ⟨v, hv, rfl⟩ := h.surj hr
    exact h.mono.monotoneOn hs.1 hv (hm ⟨hv, (h.run v hv).symm.trans e⟩)

theorem first_one {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hu : ∀ r ∈ Icc (0:ℝ) 1, F r = F s → r = s) : X.firstTime {F s} = χ s := by
  obtain ⟨r, hr, e, h1, -⟩ := h.first_eq ⟨s, hs, rfl⟩
  rw [h1, hu r hr e]

theorem openTrace : X.openTrace ⊆ F '' Ioo 0 1 := by
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨u, hu, rfl⟩ := h.surj ⟨hr.1.le, hr.2.le⟩
  refine ⟨u, ⟨?_, ?_⟩, (h.run u hu).symm⟩
  · refine lt_of_le_of_ne hu.1 fun h0 => ?_
    rw [← h0, h.zero] at hr; exact lt_irrefl _ hr.1
  · refine lt_of_le_of_ne hu.2 fun h0 => ?_
    rw [h0, h.one] at hr; exact lt_irrefl _ hr.2

end Ck

/-- An open connected set without boundary points in `A` is a component. -/
theorem isComp_of {A U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U) (hs : U ⊆ A) (hf : Disjoint (frontier U) A) : IsComp A U := by
  obtain ⟨z, hz⟩ := hc.nonempty
  refine ⟨z, hs hz, (hc.isPreconnected.subset_connectedComponentIn hz hs).antisymm ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.2 subset_closure) (fun w hw => ?_) ⟨z, mem_connectedComponentIn (hs hz), hz⟩
  by_cases h : w ∈ closure U
  · refine .inl (by_contra fun h' => Set.disjoint_left.1 hf ⟨h, fun h'' => h' (interior_subset h'')⟩ (connectedComponentIn_subset _ _ hw))
  · exact .inr h

theorem frontier_down {f : ℝ → ℂ} (hf : ProperLine f) : frontier (downSet f) = range f ∧ frontier (upSet f) = range f := by
  constructor <;> ext z
  · rw [hf.sides'.2.1.frontier_eq, Set.mem_sdiff, mem_closure_downSet hf]
    exact ⟨fun h => mem_range_of_notMem hf h.1 h.2, fun ⟨t, h⟩ => h ▸ range_notMem_sides hf t⟩
  · rw [hf.sides'.1.frontier_eq, Set.mem_sdiff, mem_closure_upSet hf]
    exact ⟨fun h => mem_range_of_notMem hf h.2 h.1, fun ⟨t, h⟩ => h ▸ (range_notMem_sides hf t).symm⟩

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ}
  {l l' : Lens} {P : ℝ → ℝ}

/-- The strip path as a curve. -/
def strip (S : ℝ → ℂ) : Curve := Curve.ofFun fun u => pt (stp S u)

namespace Run

variable (H : Run a c T B φ S)
include H

theorem cF : ContinuousOn (fun u => pt (stp S u)) (Icc 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn (stp_cont H.cS H.top H.bot)

/-- **The clock of the strip path is strictly increasing.** -/
theorem exists_ck : ∃ χ, Ck (strip S) (fun u => pt (stp S u)) χ := by
  obtain ⟨χ, h⟩ := N62_7Fin.exists_clocked H.cF
  refine ⟨χ, H.cF, h.strict fun s t hs hst ht => ?_, h.maps, h.surj, h.toClk.cont, h.toClk.zero, h.toClk.one, h.run⟩
  obtain ⟨s', h1, h2⟩ := exists_between hst
  obtain ⟨t', h3, h4⟩ := exists_between h2
  have hs' : s' ∈ Ioo (0:ℝ) 1 := ⟨hs.trans_lt h1, h2.trans_le ht⟩
  have ht' : t' ∈ Ioo (0:ℝ) 1 := ⟨hs'.1.trans h3, h4.trans_le ht⟩
  obtain ⟨l, hl, _, ⟨g1, g2⟩, v, hv, rfl⟩ := H.dens _ _ (lt_strictMono hs' ht' h3)
  have hvI := Ioo_subset_Icc_self hv
  by_contra hn
  push Not at hn
  have h5 : ∀ᶠ r in 𝓝 v, r ∈ Ioo (0:ℝ) 1 ∧ φ l r ∈ Ioo (lt s') (lt t') := by
    have h3 : ∀ᶠ r in 𝓝 v, r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhds hv.1 hv.2
    exact h3.and (((H.cont l hl).continuousAt (Icc_mem_nhds hv.1 hv.2)).eventually_mem (Ioo_mem_nhds g1 g2))
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
  have h7 : ∀ r ∈ Icc v (v + ε/2), (B l).run r = (B l).run v := by
    have hk : ∀ r ∈ Icc v (v + ε/2), r ∈ Icc (0:ℝ) 1 ∧ l.chart (exchange ((B l).run r)) = pt (stp S s) := fun r hr => by
      obtain ⟨q1, q2⟩ := h6 (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
      refine ⟨Ioo_subset_Icc_self q1, ?_⟩
      rw [← H.stp_lens hl (Ioo_subset_Icc_self q1)]
      refine hn _ ⟨h1.le.trans ?_, le_trans ?_ h4.le⟩
      · rw [← sig_lt hs']; exact Real.sigmoid_monotone q2.1.le
      · rw [← sig_lt ht']; exact Real.sigmoid_monotone q2.2.le
    intro r hr
    have hv0 := hk v ⟨le_rfl, by linarith⟩
    have hr0 := hk r hr
    have := (H.inc l hl).1.2.2.2.1.injOn (H.toBase.mem_cl hl hr0.1) (H.toBase.mem_cl hl hv0.1) (hr0.2.trans hv0.2.symm)
    rw [← N3_2.exchange_exchange ((B l).run r), this, N3_2.exchange_exchange]
  have h8 : v + ε/2 ∈ Icc (0:ℝ) 1 :=
    Ioo_subset_Icc_self (h6 (y := v + ε/2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
  have h9 := N47_2Fin.no_rest (B l) hvI h8 (by linarith) h7 1 i1
  rw [(H.ch l hl).fn, (H.ch l hl).st] at h9
  exact pole_ne_real 0 (h9.symm ▸ by simp [realPt])

/-- The whole path is in the closed gap. -/
theorem in_gap (s : ℝ) : S s ∉ downSet a.pos ∧ S s ∉ upSet c.pos := by
  rcases H.cov s with ⟨l, hl, v, hv, rfl⟩ | ⟨⟨s, hs⟩, t, ht⟩
  · rw [H.path l hl v (Ioo_subset_Icc_self hv)]
    exact H.toBase.lens_gap hl (H.toBase.lp_mem hl (Ioo_subset_Icc_self hv))
  · exact ⟨hs ▸ (range_notMem_sides H.str.la s).2, ht ▸ (range_notMem_sides H.str.lc t).1⟩

omit H in
theorem onLog {χ : ℝ → ℝ} (hX : Ck (strip S) (fun u => pt (stp S u)) χ) : (strip S).onLog = range S := by
  show packed ⁻¹' (strip S).trace = _
  rw [hX.trace]
  ext z
  constructor
  · rintro ⟨r, hr, e⟩
    have e : stp S r = pk z := OnePoint.coe_injective e
    rcases Icc_cases hr with rfl | rfl | h
    · rw [stp_zero] at e; exact absurd (e ▸ pk_mem z) one_notMem_Diam
    · rw [stp_one] at e; exact absurd (e ▸ pk_mem z) neg_one_notMem_Diam
    · rw [stp_mid S h] at e; exact ⟨_, pk_injective e⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, Ioo_subset_Icc_self (sig_mem s), congrArg pt (stp_sig S s)⟩

theorem on_wall (W : Wal a c T f Z u w) (hP : Pst T φ S f Z u w P) : range f ⊆ range S := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨s, hs, e⟩ := H.covers W hP (Ioo_subset_Icc_self (sig_mem x))
  rw [arc_sig] at e
  rcases Icc_cases hs with rfl | rfl | h
  · rw [stp_zero] at e; exact absurd (e ▸ pk_mem (f x)) one_notMem_Diam
  · rw [stp_one] at e; exact absurd (e ▸ pk_mem (f x)) neg_one_notMem_Diam
  · rw [stp_mid S h] at e; exact ⟨_, pk_injective e⟩

/-- **The strip path traverses each wall backwards.** -/
theorem backwards {e : Passage} (W : Wal a c T e.pos Z u w) (hP : Pst T φ S e.pos Z u w P) {χ : ℝ → ℝ}
    (hX : Ck (strip S) (fun u => pt (stp S u)) χ) : BackwardsOn (strip S) e.packedLine := by
  have hm : ∀ {y : ℝ}, y ∈ Icc (0:ℝ) 1 → pt (lineArc e.pos y) ∈ (fun u => pt (stp S u)) '' Icc 0 1 := fun hy =>
    (H.covers W hP hy).imp fun s hs => ⟨hs.1, congrArg pt hs.2⟩
  have key : ∀ {y y' : ℝ}, y ∈ Icc (0:ℝ) 1 → y' ∈ Icc (0:ℝ) 1 → y < y' →
      (strip S).firstTime {pt (lineArc e.pos y')} < (strip S).firstTime {pt (lineArc e.pos y)} := by
    intro y y' hy hy' h
    obtain ⟨s, hs, e1, e2, -⟩ := hX.first_eq (hm hy)
    obtain ⟨s', hs', h1, e3⟩ := H.order W hP hy.1 h hy'.2 hs (OnePoint.coe_injective e1)
    rw [e2, ← e3]
    exact (hX.first_le hs').trans_lt (hX.mono hs' hs h1)
  refine ⟨?_, ?_⟩
  · rw [packed_trace W.line, hX.trace]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hm hy
  · rw [packed_trace W.line]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ _ ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    rw [precedes_iff W.line hy hy']
    unfold Curve.precedes
    rw [hX.trace]
    constructor
    · intro h
      refine ⟨hm hy', hm hy, ?_⟩
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (key hy hy' h).le
    · rintro ⟨-, -, h⟩
      exact not_lt.1 fun h' => (key hy' hy h').not_ge h

end Run

/-- The image under the exponential map. -/
def estp (S : ℝ → ℂ) (u : ℝ) : Sph := expPacked (pt (stp S u))

theorem estp_zero (S : ℝ → ℂ) : estp S 0 = pole := by
  unfold estp expPacked
  rw [stp_zero, ite_eq_right (fun h => by have := OnePoint.coe_injective h; norm_num at this), ite_eq_left rfl]

theorem estp_one (S : ℝ → ℂ) : estp S 1 = pt 0 := by
  unfold estp expPacked
  rw [stp_one, ite_eq_left rfl]

theorem estp_mid (S : ℝ → ℂ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : estp S t = pt (Complex.exp (S (lt t))) := by
  unfold estp; rw [stp_mid S ht, N34_5FinPrj.expPacked_pk]

theorem estp_cont {S : ℝ → ℂ} (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) :
    ContinuousOn (estp S) (Icc 0 1) := by
  intro t ht
  rcases Icc_cases ht with rfl | rfl | h
  · have h1 : Tendsto (estp S) (𝓝[>] 0) (𝓝 pole) := by
      have h2 : Tendsto (fun t => pt (Complex.exp (S (lt t)))) (𝓝[>] 0) (𝓝 pole) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simp only [Complex.norm_exp]
        exact Real.tendsto_exp_atTop.comp (top.comp tendsto_lt_zero)
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      exact (estp_mid S ht).symm
    have h2 : ContinuousWithinAt (estp S) (insert 0 (Ioi 0)) 0 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, estp_zero]; exact h1)
    exact h2.mono fun x hx => hx.1.eq_or_lt.imp Eq.symm id
  · have h1 : Tendsto (estp S) (𝓝[<] 1) (𝓝 (pt 0)) := by
      have h2 : Tendsto (fun t => pt (Complex.exp (S (lt t)))) (𝓝[<] 1) (𝓝 (pt 0)) := by
        refine (OnePoint.continuous_coe.tendsto 0).comp ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [Complex.norm_exp]
        exact Real.tendsto_exp_atBot.comp (bot.comp tendsto_lt_one)
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      exact (estp_mid S ht).symm
    have h2 : ContinuousWithinAt (estp S) (insert 1 (Iio 1)) 1 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, estp_one]; exact h1)
    exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id
  · have h1 : ContinuousAt (fun t => pt (Complex.exp (S (lt t)))) t :=
      (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp cS)).continuousAt.comp (f := lt)
        (continuousOn_lt.continuousAt (Ioo_mem_nhds h.1 h.2))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
    exact (estp_mid S hs).symm

theorem Run.map_exp (H : Run a c T B φ S) : (strip S).map expPacked = Curve.ofFun (estp S) :=
  N62_7Fin.map_ofFun H.cF (estp_cont H.cS H.top H.bot)

/-- **The clause on the two sides and the two walls.** -/
theorem Run.frontiers {p : Seed} {d : Walls} (H : Run (wallLines p d).1 (wallLines p d).2 T B φ S) {Z' : Set ℝ} {u' w' : Lens → ℝ} {P' : ℝ → ℝ}
    (W : Wal (wallLines p d).1 (wallLines p d).2 T (wallLines p d).1.pos Z u w) (hP : Pst T φ S (wallLines p d).1.pos Z u w P)
    (W' : Wal (wallLines p d).1 (wallLines p d).2 T (wallLines p d).2.pos Z' u' w') (hP' : Pst T φ S (wallLines p d).2.pos Z' u' w' P') :
    sectorFrontiers p d (strip S) := by
  obtain ⟨χ, hX⟩ := H.exists_ck
  have la := H.str.la
  have lc := H.str.lc
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked (estp_cont H.cS H.top H.bot)
  have hlog := Run.onLog hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (frontier_down la).1, (frontier_down lc).2, H.backwards W hP hX, H.backwards W' hP' hX, ?_, ?_, ?_⟩
  · have := hX.run 0 i0
    rw [hX.zero] at this
    exact this.trans (congrArg pt (stp_zero S))
  · have := hX.run 1 i1
    rw [hX.one] at this
    exact this.trans (congrArg pt (stp_one S))
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := hX.openTrace hx
    exact ⟨S (lt r), (congrArg pt (stp_mid S hr)).symm⟩
  · rw [hX.trace]
    rintro _ ⟨r, hr, rfl⟩
    rcases Icc_cases hr with rfl | rfl | h
    · exact .inr (.inl (congrArg pt (stp_zero S)))
    · exact .inl (congrArg pt (stp_one S))
    · obtain ⟨g1, g2⟩ := H.in_gap (lt r)
      exact .inr (.inr ⟨S (lt r), ⟨(mem_closure_upSet la).2 g1, (mem_closure_downSet lc).2 g2⟩, (congrArg pt (stp_mid S h)).symm⟩)
  · rw [hlog]
    refine isComp_of la.sides'.2.1 ⟨let ⟨Y, h⟩ := la.sides'.2.2.2.2.2.2.2.1; ⟨_, h Y le_rfl⟩, la.sides'.2.2.2.2.2.1⟩ (fun z hz ⟨s, e⟩ => (H.in_gap s).1 (e ▸ hz)) ?_
    rw [show frontier (wallLines p d).1.below = _ from (frontier_down la).1]
    exact disjoint_compl_right_iff_subset.2 (H.on_wall W hP)
  · rw [hlog]
    refine isComp_of lc.sides'.1 ⟨let ⟨Y, h⟩ := lc.sides'.2.2.2.2.2.2.1; ⟨_, h Y le_rfl⟩, lc.sides'.2.2.2.2.1⟩ (fun z hz ⟨s, e⟩ => (H.in_gap s).2 (e ▸ hz)) ?_
    rw [show frontier (wallLines p d).2.above = _ from (frontier_down lc).2]
    exact disjoint_compl_right_iff_subset.2 (H.on_wall W' hP')
  · rw [H.map_exp, hψ.start, estp_zero]
  · rw [H.map_exp, hψ.finish, estp_one]
  · rw [H.map_exp, Set.disjoint_left]
    intro x hx
    obtain ⟨r, hr, rfl⟩ := hψ.openTrace hx
    rw [estp_mid S hr]
    rintro (h | h)
    · exact Complex.exp_ne_zero _ (OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty _ h

end IGBlueprint.Lib.N48_4Fin
