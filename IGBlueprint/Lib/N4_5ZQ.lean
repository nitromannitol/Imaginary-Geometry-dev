import IGBlueprint.Lib.N4_5ZP
import IGBlueprint.Lib.N4_5ZF

/-!
# Node 4.5: a pocket is swallowed at its closing time

For a generated simple stage and a pocket closed before the end of the path (`Good`) and before
the lifetime, the frontier of the pocket in `ℍ` lies on the trace up to the closing time: the
chart sends the real points off the side ray to the trace before the closing time (`opp_time`),
the side ray to the real line and the pole to the real exit. The pocket is bounded, so its
component off the trace up to the closing time is bounded, and by the filling property the pocket
lies in the hull at the closing time (**`pocket_sub_hull`**). With the almost sure facts of the
coupling this gives the hypothesis `hswal` of `N4_5ZP.mean_end_early_conn` (**`ae_swallow`**).

Every compact subset of a pocket lies in a connected finite union of rational closed balls inside
the pocket (`exists_Kc`); these unions form a countable family, so the conditional mean at the
end is the pocket mean for every test supported in an eligible pocket (**`mean_end_in_pocket`**).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZQ

open IGBlueprint IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZF

local notation "QH" => QuantumZipper.H

/-- **A pocket closed before the end and before the lifetime lies in the hull at its closing
time.** -/
theorem pocket_sub_hull {a : Stage} {p : Pocket} (hg : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hp : p.ofChord a.path) (hG : Good a p)
    (hcl : closeTime a p < a.life) :
    points p.dom ⊆ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal)
      ((closeTime a p).toNNReal : ℝ) := by
  set σ := (closeTime a p).toNNReal with hσdef
  have hne : p.exit ≠ pole := fun h => by
    have : closeTime a p = ⊤ := by unfold closeTime; rw [ite_eq_left h]
    rw [this] at hcl; exact absurd hcl (not_lt.2 le_top)
  have hσl : (σ : ℝ≥0∞) < a.life := by
    rw [hσdef, ENNReal.coe_toNNReal (ne_top_of_lt hcl)]; exact hcl
  set f := p.chart with hf
  set P := points p.dom with hP
  set A := a.η '' Icc 0 σ with hA
  obtain ⟨⟨⟨hU, hcont⟩, -, hfpole⟩, -⟩ := hp.2.2.2.2.1
  have hbij : BijOn f half (onSphere p.dom) := hU.2.2.1
  have hbase : p.base ⊆ p.side.physicalRay := hp.2.2.2.2.2.1
  have hPo : IsOpen P := p.dom.isOpen
  -- the chart image of the closed upper half: compact, off the pole
  have hKc : IsCompact (f '' closure half) :=
    (isClosed_closure.isCompact).image_of_continuousOn hcont
  have hfx : ∀ x : ℝ, x ∉ p.side.ray → f (pt x) ≠ pole ∧ value (f (pt x)) ∈ A := fun x hx => by
    obtain ⟨t, ht, h⟩ := opp_time hp hg hG hs (abs_nonneg x)
    obtain ⟨h1, s, hs1, hs2⟩ := h x le_rfl hx
    refine ⟨h1, s, ⟨hs1.1, hs1.2.trans ?_⟩, hs2⟩
    rw [hσdef, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ne_top_of_lt hcl)]
    exact ht.le
  have hside : ∀ x : ℝ, x ∈ p.side.ray → ∃ x' : ℝ, f (pt x) = realPt x' := fun x hx => by
    obtain ⟨x', -, h⟩ := hbase ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x', h.symm⟩
  -- every point of `f '' closure half` off `onSphere p.dom` and in `ℍ` lies on `A`
  have hfr : ∀ y ∈ closure half, y ∉ half → ∀ z ∈ QH, f y = pt z → z ∈ A := by
    intro y hy hyn z hz hfy
    by_cases hyp : y = pole
    · rw [hyp] at hfy
      have him := (exit_real hp hne).1
      have : value p.exit = z := by
        have h2 : p.exit = pt z := hfy
        rw [h2]; rfl
      rw [this] at him
      have : (0 : ℝ) < z.im := hz
      linarith
    · obtain ⟨x, rfl⟩ := IGBlueprint.Lib.N4_5B.frontier_real ⟨hy, hyn⟩ hyp
      by_cases hx : x ∈ p.side.ray
      · obtain ⟨x', hx'⟩ := hside x hx
        have : z = (x' : ℂ) := OnePoint.coe_injective (hfy.symm.trans hx')
        have h0 : (0 : ℝ) < z.im := hz
        rw [this] at h0; simp at h0
      · have h := (hfx x hx).2
        have : value (f (pt x)) = z := by
          show value (f (realPt x)) = z
          rw [hfy]; rfl
        rwa [this] at h
  have hpole : pole ∉ f '' closure half := by
    rintro ⟨y, hy, hfy⟩
    by_cases hyh : y ∈ half
    · obtain ⟨z, -, hz⟩ := hbij.mapsTo hyh
      exact OnePoint.coe_ne_infty z (hz.trans hfy)
    · by_cases hyp : y = pole
      · rw [hyp] at hfy; exact hne hfy
      · obtain ⟨x, rfl⟩ := IGBlueprint.Lib.N4_5B.frontier_real ⟨hy, hyh⟩ hyp
        by_cases hx : x ∈ p.side.ray
        · obtain ⟨x', hx'⟩ := hside x hx
          exact OnePoint.coe_ne_infty _ (hx'.symm.trans hfy)
        · exact (hfx x hx).1 hfy
  -- the pocket is bounded
  have hPb : Bornology.IsBounded P := by
    have hopen : IsOpen (f '' closure half)ᶜ := hKc.isClosed.isOpen_compl
    have h1 := ((OnePoint.isOpen_iff_of_mem' hpole).1 hopen).1
    rw [preimage_compl, compl_compl] at h1
    refine h1.isBounded.subset fun z hz => ?_
    obtain ⟨y, hy, hfy⟩ := hbij.surjOn ⟨z, hz, rfl⟩
    exact ⟨y, subset_closure hy, hfy⟩
  -- the frontier of the pocket in `ℍ` lies on `A`
  have hcl' : ∀ z ∈ QH, z ∈ closure P → z ∉ P → z ∈ A := by
    intro z hz hzc hzP
    have h1 : pt z ∈ closure (onSphere p.dom) :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hzc, rfl⟩
    have h2 : closure (onSphere p.dom) ⊆ f '' closure half :=
      closure_minimal (hbij.image_eq ▸ image_mono subset_closure) hKc.isClosed
    obtain ⟨y, hy, hfy⟩ := h2 h1
    refine hfr y hy (fun hyh => hzP ?_) z hz hfy
    obtain ⟨z', hz', he⟩ := hbij.mapsTo hyh
    rw [hfy] at he
    exact (OnePoint.coe_injective he) ▸ hz'
  -- the component of a pocket point off `A` lies in the pocket
  intro z hz
  have hPA : P ⊆ QH \ A := fun z' hz' => by
    have := IGBlueprint.Lib.N4_5ZO.pocket_sub_offAt hg hp (σ : ℝ≥0∞) hz'
    rw [IGBlueprint.Lib.N4_5ZP.offAt_eq, ENNReal.toNNReal_coe] at this
    exact this
  set V := connectedComponentIn (QH \ A) z with hV
  have hVP : V ⊆ P := by
    refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union hPo
      isClosed_closure.isOpen_compl (Set.disjoint_compl_right_iff_subset.2 subset_closure) ?_
      ⟨z, mem_connectedComponentIn (hPA hz), hz⟩
    · intro y hy
      have hyA := connectedComponentIn_subset _ _ hy
      by_cases hyP : y ∈ P
      · exact Or.inl hyP
      · refine Or.inr fun hyc => hyA.2 (hcl' y hyA.1 hyc hyP)
  refine ⟨(hPA hz).1, ?_⟩
  by_contra hzK
  obtain ⟨⟨z₁, -, hcomp⟩, hunb⟩ := hg.1.2.2 σ hσl
  have hzc : z ∈ connectedComponentIn (QH \ A) z₁ := by
    rw [hcomp]; exact ⟨(hPA hz).1, fun h => hzK h.2⟩
  have e : V = QH \ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) (σ : ℝ) := by
    rw [hV, ← connectedComponentIn_eq hzc, hcomp]
  exact hunb (e ▸ hPb.subset hVP)

/-- An eligible pocket is closed before the end of the path or the last with a fresh exit, when a
legal word has infinite lifetime. -/
theorem good_of_eligible {w : Word} {a : Stage} {p : Pocket} (hleg : w.legal → a.life = ⊤)
    (hp : p.eligible w a.path) : Good a p := by
  by_cases hl : a.life = ⊤
  · exact Or.inl (Or.inl hl)
  rcases hp.2 with h1 | h2 | ⟨hne, -, hfr⟩
  · exact Or.inl (Or.inr h1)
  · exact absurd (hleg h2) hl
  · by_cases h1 : p.last < 1
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨hl, le_antisymm hp.1.2.2.1 (not_lt.1 h1), hne, hfr⟩

/-! ### Connected unions of rational closed balls -/

/-- The closed ball with rational center and radius. -/
def cb (q : ℚ × ℚ × ℚ) : Set ℂ :=
  Metric.closedBall (((q.1 : ℝ) : ℂ) + ((q.2.1 : ℝ) : ℂ) * Complex.I) (q.2.2 : ℝ)

/-- The union of finitely many rational closed balls. -/
def Kc (s : Finset (ℚ × ℚ × ℚ)) : Set ℂ := ⋃ q ∈ s, cb q

theorem isCompact_Kc (s : Finset (ℚ × ℚ × ℚ)) : IsCompact (Kc s) :=
  s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem Kc_insert (q : ℚ × ℚ × ℚ) (s : Finset (ℚ × ℚ × ℚ)) : Kc (insert q s) = cb q ∪ Kc s := by
  unfold Kc
  rw [Finset.set_biUnion_insert]

/-- A rational closed ball around a point of an open set, inside it, and a neighborhood of the
point. -/
theorem exists_cb {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U) :
    ∃ q : ℚ × ℚ × ℚ, cb q ∈ 𝓝 x ∧ cb q ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨a, ha⟩ := exists_rat_btwn (show x.re - ε / 8 < x.re + ε / 8 by linarith)
  obtain ⟨b, hb⟩ := exists_rat_btwn (show x.im - ε / 8 < x.im + ε / 8 by linarith)
  obtain ⟨r, hr⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  set c : ℂ := ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I with hc
  have hxc : dist x c < ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : (x - c).re = x.re - a := by simp [hc]
    have h2 : (x - c).im = x.im - b := by simp [hc]
    rw [h1, h2]
    have e1 : |x.re - a| < ε / 8 := abs_lt.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have e2 : |x.im - b| < ε / 8 := abs_lt.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩
    linarith
  refine ⟨(a, b, r), ?_, fun y hy => hεU ?_⟩
  · refine Metric.closedBall_mem_nhds_of_mem ?_
    show dist x c < (r : ℝ)
    linarith [hr.1]
  · have hy' : dist y c ≤ (r : ℝ) := hy
    rw [Metric.mem_ball]
    calc dist y x ≤ dist y c + dist x c := dist_triangle_right _ _ _
      _ < ε := by linarith [hr.2]

/-- **In a connected open set, every compact set lies in a connected finite union of rational
closed balls inside the set**, containing a given base point. -/
theorem exists_Kc {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ s : Finset (ℚ × ℚ × ℚ), K ⊆ Kc s ∧ Kc s ⊆ U ∧ IsPreconnected (Kc s) ∧ x₀ ∈ Kc s := by
  set S := {x | ∃ s : Finset (ℚ × ℚ × ℚ), x ∈ Kc s ∧ x₀ ∈ Kc s ∧ Kc s ⊆ U ∧
    IsPreconnected (Kc s)} with hSdef
  -- adding a ball through a point of a good union
  have hadd : ∀ s : Finset (ℚ × ℚ × ℚ), ∀ q, ∀ y ∈ cb q, y ∈ Kc s → x₀ ∈ Kc s → Kc s ⊆ U →
      IsPreconnected (Kc s) → cb q ⊆ U → ∀ x ∈ cb q, x ∈ S := by
    intro s q y hyq hys hx₀s hsU hsc hqU x hx
    refine ⟨insert q s, ?_, ?_, ?_, ?_⟩ <;> rw [Kc_insert]
    · exact Or.inl hx
    · exact Or.inr hx₀s
    · exact union_subset hqU hsU
    · exact (convex_closedBall _ _).isPreconnected.union y hyq hys hsc
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun x ⟨s, hxs, hx₀s, hsU, hsc⟩ => by
    obtain ⟨q, hqn, hqU⟩ := exists_cb hUo (hsU hxs)
    exact Filter.mem_of_superset hqn fun z hz =>
      hadd s q x (mem_of_mem_nhds hqn) hxs hx₀s hsU hsc hqU z hz
  have hVo : IsOpen (U \ S) := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨q, hqn, hqU⟩ := exists_cb hUo hx.1
    refine Filter.mem_of_superset (inter_mem hqn (hUo.mem_nhds hx.1)) fun z hz => ⟨hz.2, ?_⟩
    rintro ⟨s, hzs, hx₀s, hsU, hsc⟩
    exact hx.2 (hadd s q z hz.1 hzs hx₀s hsU hsc hqU x (mem_of_mem_nhds hqn))
  have hx₀S : x₀ ∈ S := by
    obtain ⟨q, hqn, hqU⟩ := exists_cb hUo hx₀
    have h1 : Kc {q} = cb q := by simp [Kc]
    exact ⟨{q}, by rw [h1]; exact mem_of_mem_nhds hqn, by rw [h1]; exact mem_of_mem_nhds hqn,
      by rw [h1]; exact hqU, by rw [h1]; exact (convex_closedBall _ _).isPreconnected⟩
  have hUS : U ⊆ S := hUc.subset_left_of_subset_union hSo hVo disjoint_sdiff_right
    (fun x hx => by by_cases h : x ∈ S; exacts [Or.inl h, Or.inr ⟨hx, h⟩]) ⟨x₀, hx₀, hx₀S⟩
  -- local neighborhoods
  have hloc : ∀ x, ∃ s : Finset (ℚ × ℚ × ℚ), (x ∈ U → Kc s ∈ 𝓝 x) ∧ x₀ ∈ Kc s ∧ Kc s ⊆ U ∧
      IsPreconnected (Kc s) := fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨s, hxs, hx₀s, hsU, hsc⟩ := hUS hx
      obtain ⟨q, hqn, hqU⟩ := exists_cb hUo hx
      refine ⟨insert q s, fun _ => ?_, ?_, ?_, ?_⟩ <;> rw [Kc_insert]
      · exact Filter.mem_of_superset hqn subset_union_left
      · exact Or.inr hx₀s
      · exact union_subset hqU hsU
      · exact (convex_closedBall _ _).isPreconnected.union x (mem_of_mem_nhds hqn) hxs hsc
    · obtain ⟨s, -, hx₀s, hsU, hsc⟩ := hx₀S
      exact ⟨s, fun h => absurd h hx, hx₀s, hsU, hsc⟩
  choose sx hsxn hsx₀ hsxU hsxc using hloc
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x => Kc (sx x))
    fun x hx => hsxn x (hKU hx)
  have e : Kc (sx x₀ ∪ t.biUnion sx) = ⋃₀ insert (Kc (sx x₀)) ((fun x => Kc (sx x)) '' t) := by
    unfold Kc
    rw [Finset.set_biUnion_union, Finset.set_biUnion_biUnion, sUnion_insert, sUnion_image]
    rfl
  refine ⟨sx x₀ ∪ t.biUnion sx, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · refine hKt.trans fun z hz => ?_
    rw [sUnion_insert, sUnion_image]
    exact Or.inr hz
  · rintro z ⟨A, hA, hzA⟩
    rcases hA with rfl | ⟨x, -, rfl⟩
    exacts [hsxU _ hzA, hsxU _ hzA]
  · refine isPreconnected_sUnion x₀ _ ?_ ?_
    · rintro A (rfl | ⟨x, -, rfl⟩); exacts [hsx₀ _, hsx₀ _]
    · rintro A (rfl | ⟨x, -, rfl⟩); exacts [hsxc _, hsxc _]
  · exact ⟨_, mem_insert _ _, hsx₀ _⟩

section Ae

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

open IGBlueprint.Lib.N4_5ZE in
/-- **Almost surely, every eligible pocket closed before the lifetime lies in the hull at its
closing time.** -/
theorem ae_swallow {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → closeTime (X ω) p < (X ω).life →
      points p.dom ⊆ QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal)
        ((closeTime (X ω) p).toNNReal : ℝ) := by
  have hlaw := IGBlueprint.Lib.N4_5ZN.map_stageLaw hk.1 hw.1 hC hXm hfg
  have hsimple : ∀ᵐ ω ∂P, IGBlueprint.Lib.N2_8.SimpleStage (X ω) := by
    have h1 := IGBlueprint.Lib.N2_8Four.n2_8_of_transfer k w hk hw
      (IGBlueprint.Lib.N2_8Transfer.simpleTransfer hk hw)
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hleg : ∀ᵐ ω ∂P, w.legal → (X ω).life = ⊤ := by
    by_cases hwl : w.legal
    · have h1 := IGBlueprint.Lib.N6_3.ae_life_legal hk.1 hwl
      rw [← hlaw] at h1
      filter_upwards [ae_of_ae_map hXm.aemeasurable h1] with ω hω _ using hω
    · exact ae_of_all _ fun _ h => absurd h hwl
  filter_upwards [hsimple, hleg, hfg] with ω hs hl hfg p hp hcl
  exact pocket_sub_hull hfg.2 hs hp.1 (good_of_eligible hl hp) hcl

/-- **The mean at the end on a pocket**, for tests supported in a connected compact subset. -/
theorem mean_end_conn {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) (Φ : HTest)
    {Kc : Set ℂ} (hKc : IsCompact Kc) (hKp : IsPreconnected Kc) (hKH : Kc ⊆ QH)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Kc) (hΦK : tsupport Φ ⊆ Kc) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → Kc ⊆ points p.dom → ∀ m : ℂ → ℝ,
      IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m z * Φ z := by
  refine IGBlueprint.Lib.N4_5ZP.mean_end_pocket hk hw hC hXm hfg r hS hmono hSl hSt Φ hKc hKp
    hKH hz₀ hΦK ?_
  filter_upwards [ae_swallow hk hw hC hXm hfg] with ω hω p hp hKp' hcl
  exact hω p hp hcl (hKp' hz₀)

/-- **The mean at the end on a pocket, for every test supported in the pocket.** -/
theorem mean_end_in_pocket {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) (Φ : HTest) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible w (X ω).path → tsupport Φ ⊆ points p.dom →
      ∀ m : ℂ → ℝ, IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m z * Φ z := by
  have hall : ∀ s : Finset (ℚ × ℚ × ℚ), ∀ᵐ ω ∂P, tsupport Φ ⊆ Kc s → Kc s ⊆ QH →
      IsPreconnected (Kc s) → (Kc s).Nonempty →
      ∀ p : Pocket, p.eligible w (X ω).path → Kc s ⊆ points p.dom → ∀ m : ℂ → ℝ,
      IGBlueprint.Lib.N4_5J.PointMean k w p m →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, m z * Φ z := fun s => by
    by_cases hs : tsupport Φ ⊆ Kc s ∧ Kc s ⊆ QH ∧ IsPreconnected (Kc s) ∧ (Kc s).Nonempty
    · obtain ⟨hΦs, hsH, hsc, z₀, hz₀⟩ := hs
      filter_upwards [mean_end_conn hk hw hC hXm hfg r hS hmono hSl hSt Φ (isCompact_Kc s) hsc
        hsH hz₀ hΦs] with ω hω _ _ _ _ using hω
    · exact ae_of_all _ fun ω h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hs
  filter_upwards [ae_all_iff.2 hall] with ω hω p hp hΦp m hm
  obtain ⟨z, hz, e⟩ := hp.1.2.2.2.1
  have hpo : IsOpen (points p.dom) := p.dom.isOpen
  have hpc : IsPreconnected (points p.dom) := e ▸ isPreconnected_connectedComponentIn
  have hzp : z ∈ points p.dom := e ▸ mem_connectedComponentIn hz
  have hpH : points p.dom ⊆ QH := e ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨s, hKs, hsp, hsc, hzs⟩ := exists_Kc hpo hpc hzp Φ.hasCompactSupport hΦp
  exact hω s hKs (hsp.trans hpH) hsc ⟨z, hzs⟩ p hp hsp m hm

end Ae

end IGBlueprint.Lib.N4_5ZQ
