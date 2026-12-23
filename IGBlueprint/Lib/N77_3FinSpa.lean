import IGBlueprint.Lib.N77_3FinFirstRev
import IGBlueprint.Lib.N77_3FinDen
import IGBlueprint.Lib.N43_1FinClr
import IGBlueprint.Lib.N4_6IndexedCover
import IGBlueprint.Lib.N17_1FinCut

/-!
# Node 77.3: the beginning of a chord is close to a path

`transfer`: the beginnings of the chords of two ready words with the same sums at the origin have the same null events.
`start_near`: with positive probability the chord of a ready word, up to its first exit from a disk, is close to a part of a
given middle path which leaves the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_6ReceiverIndex

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => unitInterval

variable {k : ℝ}

/-! ### Close paths have close beginnings -/

/-- Two close paths are close in a common clock. -/
theorem fd_match {c d : Curve} {δ : ℝ} (h : c.fd d < δ) : ∃ e : 𝕀 ≃o 𝕀, ∀ u, sdist (c.rep u) (d.rep (e u)) < δ := by
  have hfd : c.fd d = matchCost c.rep d.rep := by
    conv_lhs => rw [← N17_2Chart.ofRaw_rep c, ← N17_2Chart.ofRaw_rep d]
    exact CurveBorel.fd_ofRaw _ _
  rw [hfd] at h
  have hne : Set.Nonempty {r | ∃ e : 𝕀 ≃o 𝕀, r = sSup (range fun u => sdist (c.rep u) (d.rep (e u)))} :=
    ⟨_, OrderIso.refl 𝕀, rfl⟩
  obtain ⟨_, ⟨e, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hne h
  have hb : BddAbove (range fun u => sdist (c.rep u) (d.rep (e u))) :=
    ⟨π, by rintro _ ⟨v, rfl⟩; exact CurveBorel.sdist_le_pi _ _⟩
  exact ⟨e, fun u => lt_of_le_of_lt (le_csSup hb ⟨u, rfl⟩) h1⟩

/-- The beginning of a path as a raw path. -/
theorem part_raw (c : Curve) (T : 𝕀) : ∃ p : RawCurve, c.part 0 T = Curve.ofRaw p ∧ ∀ u : 𝕀, p u = c.run (T * u) := by
  refine ⟨⟨fun u => c.run (T * u), (N17_2Window.continuous_run c).comp (by fun_prop)⟩, N17_2Chart.ofFun_eq fun u => ?_,
    fun u => rfl⟩
  show c.run (T * u) = c.run (0 + (T - 0) * u)
  congr 1; ring

/-- **Close beginnings.** -/
theorem fd_cut {c d : Curve} {δ : ℝ} (e : 𝕀 ≃o 𝕀) (h : ∀ u, sdist (c.rep u) (d.rep (e u)) < δ) (T : 𝕀) :
    (c.part 0 (e.symm T)).fd (d.part 0 T) ≤ δ := by
  obtain ⟨p, hp, hpu⟩ := part_raw c (e.symm T)
  obtain ⟨q, hq, hqu⟩ := part_raw d T
  rw [hp, hq, CurveBorel.fd_ofRaw]
  set S := e.symm T with hS
  have hST : e S = T := e.apply_symm_apply T
  rcases eq_or_lt_of_le T.2.1 with h0 | h0
  · have hT0 : T = 0 := Subtype.ext h0.symm
    have hS0 : S = 0 := by rw [hS, hT0]; exact e.symm.map_bot
    refine matchCost_le p q (OrderIso.refl _) δ fun u => ?_
    rw [hpu, show (OrderIso.refl 𝕀) u = u from rfl, hqu]
    have h1 := (h 0).le
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, show e 0 = 0 from e.map_bot] at h1
    simpa [hS0, hT0] using h1
  have hS1 : 0 < (S : ℝ) := by
    refine lt_of_le_of_ne S.2.1 fun h1 => h0.ne ?_
    have : S = 0 := Subtype.ext h1.symm
    rw [← hST, this, show e 0 = 0 from e.map_bot]; rfl
  have mS : ∀ u : 𝕀, (S : ℝ) * u ∈ 𝕀 := fun u => unitInterval.mul_mem S.2 u.2
  have hle : ∀ u : 𝕀, ((e ⟨(S : ℝ) * u, mS u⟩ : 𝕀) : ℝ) ≤ T := fun u => by
    have h1 : (⟨(S : ℝ) * u, mS u⟩ : 𝕀) ≤ S := mul_le_of_le_one_right S.2.1 u.2.2
    have h2 := e.monotone h1
    rw [hST] at h2; exact h2
  let e₀ : 𝕀 → 𝕀 := fun u => ⟨(e ⟨(S : ℝ) * u, mS u⟩ : ℝ) / T, div_nonneg (e _).2.1 h0.le, (div_le_one h0).2 (hle u)⟩
  have hs : StrictMono e₀ := fun a b hab => by
    have h1 : (⟨(S : ℝ) * a, mS a⟩ : 𝕀) < ⟨(S : ℝ) * b, mS b⟩ := mul_lt_mul_of_pos_left (show (a : ℝ) < b from hab) hS1
    exact div_lt_div_of_pos_right (show ((e _ : 𝕀) : ℝ) < (e _ : 𝕀) from e.strictMono h1) h0
  have hsur : Function.Surjective e₀ := fun y => by
    have m1 : (T : ℝ) * y ∈ 𝕀 := unitInterval.mul_mem T.2 y.2
    have h1 : e.symm ⟨(T : ℝ) * y, m1⟩ ≤ S := e.symm.monotone (mul_le_of_le_one_right T.2.1 y.2.2 : (⟨(T : ℝ) * y, m1⟩ : 𝕀) ≤ T)
    refine ⟨⟨(e.symm ⟨(T : ℝ) * y, m1⟩ : 𝕀) / S, div_nonneg (e.symm _).2.1 hS1.le, (div_le_one hS1).2 h1⟩, Subtype.ext ?_⟩
    have h2 : (⟨(S : ℝ) * ((e.symm ⟨(T : ℝ) * y, m1⟩ : 𝕀) / S), by
        rw [mul_div_cancel₀ _ hS1.ne']; exact (e.symm _).2⟩ : 𝕀) = e.symm ⟨(T : ℝ) * y, m1⟩ :=
      Subtype.ext (mul_div_cancel₀ _ hS1.ne')
    show ((e ⟨(S : ℝ) * ((e.symm ⟨(T : ℝ) * y, m1⟩ : 𝕀) / S), _⟩ : 𝕀) : ℝ) / T = y
    rw [h2, e.apply_symm_apply]
    exact mul_div_cancel_left₀ _ h0.ne'
  let e' := StrictMono.orderIsoOfSurjective e₀ hs hsur
  refine matchCost_le p q e' δ fun u => ?_
  have h1 := (h ⟨(S : ℝ) * u, mS u⟩).le
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h1
  have h3 : (T : ℝ) * (e' u : 𝕀) = (e ⟨(S : ℝ) * u, mS u⟩ : 𝕀) := mul_div_cancel₀ _ h0.ne'
  rw [hpu, hqu, h3]
  exact h1

/-! ### Cuts of cuts -/

/-- The first visit of a larger set, read on the path up to the first visit of a smaller one. -/
theorem through_through {c : Curve} {A B : Set Sph} (hAB : A ⊆ B) : (c.through A).through B = c.through B := by
  have hTA := N15_3G1Cut.firstTime_mem c A
  have hTB := N15_3G1Cut.firstTime_mem c B
  have hle : c.firstTime B ≤ c.firstTime A := by
    refine le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_
    rcases hs with rfl | hs
    · exact hTB.2
    · exact N15_3G1Cut.firstTime_le hs.1 (hAB hs.2)
  have hTS := N15_3G1Cut.firstTime_mem (c.through A) B
  have e1 : (c.through A).through B = c.part 0 (c.firstTime A * (c.through A).firstTime B) := N1_1.part_part c hTA hTS
  rw [e1]
  show _ = c.part 0 (c.firstTime B)
  congr 1
  have hr : ∀ u ∈ 𝕀, (c.through A).run u = c.run (c.firstTime A * u) := fun u hu => N17_1Fin.part_run c hTA hu
  rcases hTA.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact le_antisymm hTB.1 (h0 ▸ hle)
  refine le_antisymm (le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_) ?_
  · rcases hs with rfl | hs
    · exact (unitInterval.mul_mem hTA hTS).2
    · rcases le_total s (c.firstTime A) with h1 | h1
      · have h2 : s / c.firstTime A ∈ 𝕀 := ⟨div_nonneg hs.1.1 h0.le, (div_le_one h0).2 h1⟩
        have h3 := N15_3G1Cut.firstTime_le h2 (by rw [hr _ h2, mul_div_cancel₀ _ h0.ne']; exact hs.2)
        rw [le_div_iff₀ h0] at h3; linarith
      · exact (mul_le_of_le_one_right hTA.1 hTS.2).trans h1
  · rw [← div_le_iff₀' h0]
    refine le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_
    rcases hs with rfl | hs
    · exact (div_le_one h0).2 hle
    · rw [div_le_iff₀' h0]
      exact N15_3G1Cut.firstTime_le (unitInterval.mul_mem hTA hs.1) (by rw [← hr _ hs.1]; exact hs.2)

/-! ### The comparison near the origin -/

/-- **The beginnings of the chords of two words with the same sums at the origin.** -/
theorem transfer (hk : 0 < k) {u v : Word} (hu : u.ready) (hv : v.ready) {N : Nest} (hN : N.valid) (h1 : unobstructed N u)
    (h2 : unobstructed N v) (hc : ∀ s, u.cum s 0 = v.cum s 0) {M : Set Curve} (hM : MeasurableSet M)
    (h : ∀ᵐ X ∂chordal k u, X.through N.inner.edge.trace ∉ M) : ∀ᵐ X ∂chordal k v, X.through N.inner.edge.trace ∉ M := by
  have v0 := N4_6.idLaunch_valid hN hu
  have v1 := N4_6.idLaunch_valid hN hv
  have hE := ((N4_1Final.n4_1 k hk).1 N _ _ hN v0 v1 (N4_6.matches_of_flat hN k hu.1 hv.1 h1 h2 hc)).1
  have hS : MeasurableSet {y : Curve × Fld N.middle.inside | y.1 ∉ M} := (measurable_fst hM).compl
  have e : ∀ {w : Word} (hw : w.ready), (∀ᵐ X ∂chordal k w, X.through N.inner.edge.trace ∉ M) ↔
      ∀ᵐ y ∂(N4_6.idLaunch w).experiment N k, y.1 ∉ M := fun {w} hw => by
    have h3 : (∀ᵐ y ∂(N4_6.idLaunch w).experiment N k, y.1 ∉ M) ↔ ∀ᵐ x ∂paired k w,
        (N4_6.idLaunch w).segment N x.1 ∉ M := ae_map_iff (N4_1.experiment_aemeasurable hN (N4_6.idLaunch_valid hN hw) hk) hS
    have hS' : MeasurableSet {X : Curve | X.through N.inner.edge.trace ∉ M} :=
      (N37_3.measurable_through (N37_3.isCompact_trace _).isClosed hM).compl
    rw [h3, ← N4_5ZT.paired_fst hk hw.1, ae_map_iff measurable_fst.aemeasurable hS']
    refine eventually_congr ?_
    filter_upwards [N4_1.ae_paired_geom hk hw.1] with x hx
    rw [N4_6.segment_id hN hw hx.1 hx.2]
  exact (e hv).2 (hE.2.ae_le ((e hu).1 h))

/-! ### The first exit from a disk -/

/-- The complement of an open disk. -/
def circ (ρ : ℝ) : Set Sph := (pt '' ball (0 : ℂ) ρ)ᶜ

theorem circ_closed (ρ : ℝ) : IsClosed (circ ρ) := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl

theorem zero_circ {ρ : ℝ} (hρ : 0 < ρ) : pt 0 ∉ circ ρ := fun h => h ⟨0, mem_ball_self hρ, rfl⟩

theorem far_circ {ρ : ℝ} : far ρ ⊆ circ ρ := compl_subset_compl.2 (image_mono ball_subset_closedBall)

/-- The paths which end outside the disk and are close to a beginning of `a` before the time `t₁`. -/
def Snr (a : Curve) (ρ t₁ ε : ℝ) : Set Curve := {b | (∃ s ∈ Icc 0 t₁, (a.part 0 s).fd b < ε) ∧ b.finish ∈ circ ρ}

theorem snr_meas (a : Curve) (ρ t₁ ε : ℝ) : MeasurableSet (Snr a ρ t₁ ε) := by
  have h1 : IsOpen {b : Curve | ∃ s ∈ Icc 0 t₁, (a.part 0 s).fd b < ε} := by
    rw [show {b : Curve | ∃ s ∈ Icc 0 t₁, (a.part 0 s).fd b < ε} = ⋃ s ∈ Icc 0 t₁, {b : Curve | (a.part 0 s).fd b < ε} by
      ext; simp]
    exact isOpen_biUnion fun s _ => isOpen_lt (continuous_const.dist continuous_id) continuous_const
  exact h1.measurableSet.inter ((circ_closed ρ).preimage N17_2Ends.continuous_finish).measurableSet

theorem near_zero_mark (w : Word) : ∃ m : ℝ, 0 < m ∧ ∀ s, ∀ x ∈ w.sites s, x ∈ Ioo (-m) m → x = 0 := by
  have hf : (w.marks \ {0}).Finite := (N7_1H.finite_marks w).sdiff
  obtain ⟨m, hm, h⟩ := Metric.isOpen_iff.1 hf.isClosed.isOpen_compl 0 (fun h => h.2 rfl)
  refine ⟨m, hm, fun s x hx hxm => by_contra fun h0 => ?_⟩
  exact h (show x ∈ ball (0 : ℝ) m by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact hxm)
    ⟨N6_3Fin.sites_marks hx, h0⟩

/-- **The beginning of the chord is close to the path with positive probability.** -/
theorem start_near (hk : flowing k) {w : Word} (hw : w.ready) {a : Curve} (ha : Middle a) {ρ ε t₁ : ℝ} (hε : 0 < ε)
    (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (h1 : a.run t₁ ∈ far ρ) : ¬ ∀ᵐ X ∂chordal k w, X.through (circ ρ) ∉ Snr a ρ t₁ ε := by
  intro hall
  obtain ⟨m, hm, hmw⟩ := near_zero_mark w
  have hac := N17_2Window.continuous_run a
  have hK' : IsCompact (a.run '' Icc 0 t₁) := isCompact_Icc.image hac
  have hpole : pole ∉ a.run '' Icc 0 t₁ := by
    rintro ⟨u, hu, e⟩
    have := ha.2.1 ⟨hu.1, hu.2.trans ht₁.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans ha.1.2.1.symm)
    linarith [hu.2, ht₁.2]
  have hK : IsCompact (value '' (a.run '' Icc 0 t₁)) := hK'.image_of_continuousOn fun y hy =>
    (N4_5.continuousAt_value fun h => hpole (h ▸ hy)).continuousWithinAt
  have hKpt : ∀ z ∈ value '' (a.run '' Icc 0 t₁), pt z ∈ a.run '' Icc 0 t₁ := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [N4_5.pt_value' fun h => hpole (h ▸ hy)]
  have hsub : a.run '' Icc 0 t₁ ⊆ closure half := (image_mono (Icc_subset_Icc_right ht₁.2.le)).trans ha.1.2.2
  obtain ⟨j, hj, hcov⟩ := N4_6IndexedCover.exists_indexed_cover hK (fun z hz => N6_4Fin.im_of_closure (hsub (hKpt z hz)))
    (l := -m) (r := m) (by linarith) hm fun z hz hz0 => by
      obtain ⟨u, hu, e⟩ := hKpt z hz
      rcases hu.1.eq_or_lt with h2 | h2
      · rw [← h2, show a.run 0 = pt 0 from ha.1.1] at e
        rw [← OnePoint.coe_injective (X := ℂ) e]; exact ⟨by simpa using hm, by simpa using hm⟩
      · have h3 : a.run u ∈ half := ha.2.2 ⟨u, ⟨h2, hu.2.trans_lt ht₁.2⟩, rfl⟩
        rw [e] at h3
        have := N17_2Chart.mem_half.1 h3
        exact absurd hz0 (ne_of_gt this)
  set N := nest j with hN
  have hNv : N.valid := nest_valid j
  set E := N.inner.edge.trace with hE
  have hEc : IsClosed E := (N37_3.isCompact_trace _).isClosed
  have hKE : a.run '' Icc 0 t₁ ⊆ Eᶜ := fun y hy => by
    have h2 := (hcov (value y) ⟨y, hy, rfl⟩).2
    rwa [N4_5.pt_value' fun h => hpole (h ▸ hy)] at h2
  obtain ⟨δ₁, hδ₁, h2⟩ := hK'.exists_thickening_subset_open hEc.isOpen_compl hKE
  obtain ⟨δ₂, hδ₂, h3⟩ := Metric.isOpen_iff.1 (far_open ρ) _ h1
  set δ := min (min δ₁ δ₂) (ε / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  set B := circ ρ ∪ E with hB
  have hBc : IsClosed B := (circ_closed ρ).union hEc
  set M : Set Curve := {b | b.through B ∈ Snr a ρ t₁ ε} with hM
  have hMm : MeasurableSet M := N37_3.measurable_through hBc (snr_meas a ρ t₁ ε)
  obtain ⟨-, hr⟩ := N42_1Fin.ready_iff.1 hw
  have hu := N37_3.adjacent_ready (hr .left) (hr .right)
  have key := transfer hk.1 hw hu hNv (M := M) (fun s x hx hxf => hmw s x hx (hj hxf)) (fun s x hx _ => by
      obtain ⟨b, hb⟩ := hx
      cases s <;> simpa [Word.adjacent, Word.atSide, Side.select] using congrArg Prod.fst (List.mem_singleton.1 hb))
    (fun s => by rw [N5_3Fin.cum_adjacent _ _ _ le_rfl]; cases s <;> rfl) hMm (hall.mono fun X hX hXM => by
      have h4 : X.through B ∈ Snr a ρ t₁ ε := by
        rw [← through_through (c := X) (subset_union_right : E ⊆ B)]; exact hXM
      refine hX ?_
      rwa [through_of_mem subset_union_left (show X.run (X.firstTime B) ∈ circ ρ from by
        have := h4.2; rwa [through_fin] at this)])
  refine supp_adj hk (hr .left) (hr .right) a ha δ hδ0 (measure_mono_null (fun X hX => ?_) (ae_iff.1 key))
  refine not_not.2 ?_
  show (X.through E).through B ∈ Snr a ρ t₁ ε
  rw [through_through subset_union_right]
  obtain ⟨e, he⟩ := fd_match (show a.fd X < δ from hX)
  have hd : ∀ u, dist (X.rep (e u)) (a.rep u) < δ := fun u => by
    rw [dist_comm]; exact (CurveBorel.dist_le_sdist _ _).trans_lt (he u)
  set t : 𝕀 := ⟨t₁, ht₁.1.le, ht₁.2.le⟩ with ht
  have h4 : X.run (e t : 𝕀) ∈ B := by
    refine .inl (far_circ (h3 ?_))
    rw [N17_2Chart.run_coe, mem_ball, show a.run t₁ = a.rep t from N17_2Chart.run_coe a t]
    exact (hd t).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hT := N15_3G1Cut.firstTime_mem X B
  set T : 𝕀 := ⟨X.firstTime B, hT⟩ with hTd
  have hTB : X.run T ∈ B := N4_6ClosedHit.first_hits hBc (not_disjoint_iff.2 ⟨_, ⟨_, (e t).2, rfl⟩, h4⟩)
  have hTt : T ≤ e t := N15_3G1Cut.firstTime_le (e t).2 h4
  have hSt : e.symm T ≤ t := by rw [← e.symm_apply_apply t]; exact e.symm.monotone hTt
  have h5 := fd_cut e he T
  refine ⟨⟨(e.symm T : 𝕀), ⟨(e.symm T).2.1, hSt⟩, h5.trans_lt ((min_le_right _ _).trans_lt (by linarith))⟩, ?_⟩
  rw [through_fin]
  refine hTB.resolve_right fun h6 => ?_
  refine h2 (mem_thickening_iff.2 ⟨a.run (e.symm T : 𝕀), ⟨_, ⟨(e.symm T).2.1, hSt⟩, rfl⟩, ?_⟩) h6
  have h7 := hd (e.symm T)
  rw [e.apply_symm_apply] at h7
  rw [N17_2Chart.run_coe, N17_2Chart.run_coe]
  exact h7.trans_le ((min_le_left _ _).trans (min_le_left _ _))

end IGBlueprint.Lib.N77_3Fin.Sup
