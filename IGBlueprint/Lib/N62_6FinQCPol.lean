import IGBlueprint.Lib.N62_1FinCor
import IGBlueprint.Lib.N62_5FinLaw
import IGBlueprint.Lib.N43_4FinPln
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N62_6FinQCTol
import IGBlueprint.Lib.N47_3FinCrv

/-!
# Node 62.6, `CopiesStep`: a stem which ends at the pole has no seam of its own

`no_three`: a chart of a component of the complement of the curve has at most two points over the pole, so a hydrodynamic chart cannot take both
corners to the pole. `seam_pole`: for almost every stem which ends at the pole, `seam` is one of three numbers which do not depend on the stem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half)
open IGBlueprint.Lib.N59_2Fin (pt_mem_closure continuous_run)

theorem acc_mem {f : SphereMap} {U : Region} (hf : Extended f half U) {e : Sph} (he : e ∉ U) {p : Sph} (hp : p ∈ closure half) (h : f p = e) :
    T p ∈ accesses (f ∘ T.symm) e := by
  refine ⟨?_, by rw [Function.comp_apply, T.symm_apply_apply]; exact h⟩
  have h3 : T p ∈ closure disc := by
    rw [← T_image_half, ← T.image_closure]; exact mem_image_of_mem T hp
  obtain ⟨z, hz, h4⟩ := SphereRiemann.closure_disc_subset h3
  refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h5 => ?_)), h4⟩
  have h6 : T p ∈ T '' half := by rw [T_image_half, ← h4]; exact ⟨z, mem_ball_zero_iff.2 h5, rfl⟩
  obtain ⟨p', hp', h7⟩ := h6
  rw [T.injective h7] at hp'
  exact he (h ▸ hf.1.2.2.1.mapsTo hp')

theorem lower_conn : IsConnected (halfᶜ \ {pole} : Set Sph) := by
  have e : (halfᶜ \ {pole} : Set Sph) = pt '' {z : ℂ | z.im ≤ 0} := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      refine ⟨fun h => absurd rfl h.2, ?_⟩
      rintro ⟨z, -, hz⟩
      exact absurd hz (OnePoint.coe_ne_infty z)
    | coe z =>
      refine ⟨fun h => ⟨z, N15_3Acc.mem_compl_half.1 h.1, rfl⟩, ?_⟩
      rintro ⟨w, hw, h⟩
      obtain rfl : w = z := OnePoint.coe_injective h
      exact ⟨N15_3Acc.mem_compl_half.2 hw, OnePoint.coe_ne_infty w⟩
  rw [e]
  have h1 : Convex ℝ {z : ℂ | z.im ≤ 0} := convex_halfSpace_im_le 0
  exact ((h1.isPathConnected ⟨0, by simp⟩).isConnected).image _ OnePoint.continuous_coe.continuousOn

/-- **At most two points over the pole.** -/
theorem no_three {f : SphereMap} {S : Set Sph} {U : Region} (hS : IsClosed (halfᶜ ∪ S)) (hc : IsConnected (S \ {pole}))
    (hU : IsComp (halfᶜ ∪ S)ᶜ U) (hf : Extended f half U) (h0 : f pole = pole) {e₁ e₂ : ℝ} (h1 : f (realPt e₁) = pole)
    (h2 : f (realPt e₂) = pole) : e₁ = e₂ := by
  by_contra hne
  have hcomp : componentsOf ((halfᶜ ∪ S) \ {pole}) ⊆
      {connectedComponentIn ((halfᶜ ∪ S) \ {pole}) lower_conn.nonempty.some, connectedComponentIn ((halfᶜ ∪ S) \ {pole}) hc.nonempty.some} := by
    rintro _ ⟨p, ⟨hp, hpx⟩, rfl⟩
    rcases hp with hp | hp
    · left
      exact (connectedComponentIn_eq ((lower_conn.isPreconnected.subset_connectedComponentIn lower_conn.nonempty.some_mem
        (sdiff_subset_sdiff_left subset_union_left)) ⟨hp, hpx⟩)).symm
    · right
      exact (connectedComponentIn_eq ((hc.isPreconnected.subset_connectedComponentIn hc.nonempty.some_mem
        (sdiff_subset_sdiff_left subset_union_right)) ⟨hp, hpx⟩)).symm
  have hle := SectorSeparation.accesses_le hS hU (N46_2Fin.disc_ext hf) pole ((Set.toFinite _).subset hcomp)
  have h3 : (accesses (f ∘ T.symm) pole).encard ≤ 2 :=
    hle.trans ((encard_le_encard hcomp).trans ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num)))
  have hpU : pole ∉ U := fun h => by
    obtain ⟨p, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _ h (Or.inl N15_3Acc.pole_mem_compl_half)
  have hr : ∀ e : ℝ, realPt e ∈ closure half := fun e => pt_mem_closure (by simp)
  have hpc : pole ∈ closure half := N1_1.pole_mem_closure_half
  have h4 : ({T pole, T (realPt e₁), T (realPt e₂)} : Set Sph) ⊆ accesses (f ∘ T.symm) pole := by
    rintro _ (rfl | rfl | rfl)
    · exact acc_mem hf hpU hpc h0
    · exact acc_mem hf hpU (hr _) h1
    · exact acc_mem hf hpU (hr _) h2
  have hp : ∀ e : ℝ, pole ≠ realPt e := fun e => OnePoint.infty_ne_coe _
  have h12 : realPt e₁ ≠ realPt e₂ := fun h => hne (Complex.ofReal_injective (OnePoint.coe_injective h))
  have h5 : ({T pole, T (realPt e₁), T (realPt e₂)} : Set Sph).encard = 3 := by
    rw [encard_insert_of_notMem, encard_pair (T.injective.ne h12)]
    · norm_num
    · rintro (h | h)
      · exact hp _ (T.injective h)
      · exact hp _ (T.injective h)
  have h6 := (encard_le_encard h4).trans h3
  rw [h5] at h6
  exact absurd h6 (by norm_num)

/-! ### The charts of a curve with its end at the pole -/

/-- `f` is a hydrodynamic chart of `E`. -/
def Hy (E : Set ℂ) (c : ℝ≥0) (f : SphereMap) : Prop :=
  Extended f half (pt '' E) ∧ f pole = pole ∧ Tendsto (fun z => z * (z - localCoord f z)) (cocompact ℂ ⊓ 𝓟 H) (𝓝 (2*(c : ℂ)))

def chartOf (E : Set ℂ) : ℝ≥0 × SphereMap := Classical.epsilon fun p => Hy E p.1 p.2

def crn (E : Set ℂ) (x : ℝ) : ℝ × ℝ :=
  Classical.epsilon fun p : ℝ × ℝ => p.1 < p.2 ∧ Hy E (chartOf E).1 (chartOf E).2 ∧
    {v : ℝ | (chartOf E).2 (realPt v) = realPt x} = {p.1,p.2} ∧
    BijOn (fun v => (value ((chartOf E).2 (realPt v))).re) (Iio p.1) (Iio x) ∧
    BijOn (fun v => (value ((chartOf E).2 (realPt v))).re) (Ioi p.2) (Ioi x)

theorem chart_eq (c : Curve) : c.hydroChart = (chartOf (c.halfCut.exterior 1)).2 := rfl
theorem crn_eq (c : Curve) : N62_5Fin.cornersC c = crn (c.halfCut.exterior 1) (N62_5Fin.endOf c) := rfl

/-- A curve in the half-plane up to its end at the pole. -/
structure Up (c : Curve) : Prop where
  finish : c.finish = pole
  mem : ∀ s ∈ Ico (0 : ℝ) 1, c.run s ∈ half

theorem Up.trace_sub {c : Curve} (h : Up c) : c.trace ⊆ insert pole half := by
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.2.eq_or_lt with h1 | h1
  · left; rw [h1]; exact h.finish
  · exact Or.inr (h.mem s ⟨hs.1, h1⟩)

theorem Up.conn {c : Curve} (h : Up c) : IsConnected (c.trace \ {pole}) := by
  have e : c.trace \ {pole} = c.run '' Ico 0 1 := by
    ext u
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hne⟩
      refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h1 => hne ?_⟩, rfl⟩
      rw [h1]; exact h.finish
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩, fun h1 => N1_1.pole_not_mem_half (h1 ▸ h.mem s hs)⟩
  rw [e]
  exact (isConnected_Ico zero_lt_one).image _ (continuous_run c).continuousOn

theorem comp_pt {A : Set ℂ} {z : ℂ} (hz : z ∈ A) : pt '' connectedComponentIn A z = connectedComponentIn (pt '' A) (pt z) := by
  refine subset_antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩ (image_mono (connectedComponentIn_subset _ _))
  · have hr : connectedComponentIn (pt '' A) (pt z) ⊆ range pt := (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
    have h1 : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' A) (pt z)) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap hr
    have h2 : pt ⁻¹' connectedComponentIn (pt '' A) (pt z) ⊆ connectedComponentIn A z :=
      h1.subset_connectedComponentIn (mem_connectedComponentIn ⟨z, hz, rfl⟩) fun w hw => by
        obtain ⟨v, hv, he⟩ := connectedComponentIn_subset _ _ hw
        rwa [← OnePoint.coe_injective he]
    intro p hp
    obtain ⟨w, rfl⟩ := hr hp
    exact ⟨w, h2 hp, rfl⟩

theorem mem_track {c : Curve} {w : ℂ} (hw : w ∈ H) : w ∈ c.halfCut.track 1 ↔ pt w ∈ c.trace := by
  constructor
  · rintro ⟨s, hs, h⟩
    have h1 : value (c.run s) = w := h
    refine ⟨s, ⟨s.2, by exact_mod_cast hs.2⟩, ?_⟩
    by_cases h2 : c.run s = pole
    · rw [h2] at h1
      have h3 : (0 : ℝ) < w.im := hw
      rw [← h1, show value pole = 0 from rfl] at h3
      simp at h3
    · rw [← h1]; exact (N4_5.pt_value' h2).symm
  · rintro ⟨s, hs, h⟩
    refine ⟨⟨s, hs.1⟩, ⟨zero_le, ?_⟩, ?_⟩
    · exact_mod_cast hs.2
    · show value (c.run s) = w
      rw [h]; rfl

/-- The three cases of the chart of a curve with its end at the pole. -/
theorem chart_cases {c : Curve} (h : Up c) :
    c.halfCut.exterior 1 = H \ Classical.epsilon (fun _ : Set ℂ => False) ∨ (¬ ∃ p : ℝ≥0 × SphereMap, Hy (c.halfCut.exterior 1) p.1 p.2) ∨
      ((chartOf (c.halfCut.exterior 1)).2 pole = pole ∧ ContinuousOn (chartOf (c.halfCut.exterior 1)).2 (closure half) ∧
        ∀ l r : ℝ, (chartOf (c.halfCut.exterior 1)).2 (realPt l) = pole → (chartOf (c.halfCut.exterior 1)).2 (realPt r) = pole → l = r) := by
  by_cases h1 : ∃ K, InteractingSLE.IsFilling K (c.halfCut.track 1)
  swap
  · left
    unfold HalfPath.exterior
    congr 2
    funext K
    exact propext ⟨fun hK => h1 ⟨K, hK⟩, False.elim⟩
  right
  by_cases h2 : ∃ p : ℝ≥0 × SphereMap, Hy (c.halfCut.exterior 1) p.1 p.2
  swap
  · exact Or.inl h2
  right
  obtain ⟨a1, a2, a3⟩ : Hy (c.halfCut.exterior 1) (chartOf (c.halfCut.exterior 1)).1 (chartOf (c.halfCut.exterior 1)).2 := Classical.epsilon_spec h2
  refine ⟨a2, a1.2, fun l r b1 b2 => ?_⟩
  obtain ⟨⟨z, hz, h3⟩, -⟩ := Classical.epsilon_spec h1
  have h4 : c.halfCut.exterior 1 = connectedComponentIn (QuantumZipper.H \ c.halfCut.track 1) z := h3.symm
  have hcl : IsClosed (halfᶜ ∪ c.trace) := N15_3Acc.isClosed_compl_half.union (isCompact_Icc.image (continuous_run c)).isClosed
  have e1 : (halfᶜ ∪ c.trace)ᶜ = pt '' (QuantumZipper.H \ c.halfCut.track 1) := by
    ext p
    rw [compl_union, compl_compl]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hp⟩
      exact ⟨w, ⟨hw, fun h5 => hp ((mem_track hw).1 h5)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h5⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun hp => h5 ((mem_track hw).2 hp)⟩
  have hz' : z ∈ QuantumZipper.H \ c.halfCut.track 1 := by
    by_contra h5
    have h6 := connectedComponentIn_eq_empty h5
    rw [h6] at h3
    rw [← h3] at hz; exact hz
  refine no_three hcl h.conn ⟨pt z, ?_, ?_⟩ a1 a2 b1 b2
  · rw [e1]; exact ⟨z, hz', rfl⟩
  · rw [h4, comp_pt hz', e1]

/-! ### The seam -/

/-- The predicate of the seam, for a fixed chart and fixed corners. -/
def SeamP (f : SphereMap) (l r : ℝ) (c : Curve) (p : ℝ) : Prop :=
  p ∈ Ioo l r ∧ ∀ s : Side, ((linePiece p (s.select l r)).map f).suffixOf c ∧ InjOn f (realPt '' uIoo p (s.select l r))

theorem seam_eq (c : Curve) : N62_5Fin.seamC c = Classical.epsilon (SeamP c.hydroChart (N62_5Fin.cornersC c).1 (N62_5Fin.cornersC c).2 c) := rfl

/-- The same for the constant curve at the pole. -/
def SeamP₀ (f : SphereMap) (l r p : ℝ) : Prop :=
  p ∈ Ioo l r ∧ ∀ s : Side, (linePiece p (s.select l r)).map f = Curve.const pole ∧ InjOn f (realPt '' uIoo p (s.select l r))

/-- The curve which `ofFun` returns for a function which is not continuous. -/
def junk : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

/-- The test points of the chart `f`. -/
def tests (f : SphereMap) (z : ℂ) : Set ℂ :=
  {w | w ∈ H ∧ w ≠ z ∧ (pt w ∈ range (fun q : ℚ => f (realPt q)) ∨ w = Classical.epsilon fun w : ℂ => w ∈ H ∧ w ≠ z ∧ pt w ∈ junk.trace)}

theorem tests_countable (f : SphereMap) (z : ℂ) : (tests f z).Countable := by
  refine Countable.mono (s₂ := pt ⁻¹' range (fun q : ℚ => f (realPt q)) ∪ {Classical.epsilon fun w : ℂ => w ∈ H ∧ w ≠ z ∧ pt w ∈ junk.trace})
    (fun w hw => hw.2.2) (((countable_range _).preimage_of_injOn OnePoint.coe_injective.injOn).union (countable_singleton _))

theorem const_of {c : Curve} {a : Sph} (h : c.trace ⊆ {a}) : c = Curve.const a := by
  rw [← N62_7Fin.ofFun_run c]
  refine N62_7Fin.ofFun_congr continuousOn_const fun u hu => ?_
  exact (h ⟨u, hu, rfl⟩).symm

theorem ofFun_cases (F : ℝ → Sph) : ((Curve.ofFun F).trace = F '' Icc 0 1) ∨ Curve.ofFun F = junk := by
  by_cases h : ∃ p : RawCurve, ∀ u, p u = F u
  · left
    obtain ⟨p, hp⟩ := h
    rw [N17_2Chart.ofFun_eq hp, N15_3G1Cut.trace_ofRaw]
    ext y
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, u.2, (hp u).symm⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, hp ⟨u, hu⟩⟩
  · right
    unfold Curve.ofFun junk
    congr 2
    funext p
    exact propext ⟨fun hp => h ⟨p, hp⟩, False.elim⟩

theorem suffix_const {c : Curve} (h : Up c) {f : SphereMap} {z : ℂ} (hD : ∀ w ∈ tests f z, pt w ∉ c.trace) {p e : ℝ} (hpe : p ≠ e)
    (hi : InjOn f (realPt '' uIoo p e)) (hs : ((linePiece p e).map f).suffixOf c) : (linePiece p e).map f = Curve.const pole := by
  obtain ⟨t, ht, hJ⟩ := hs
  have hsub : ((linePiece p e).map f).trace ⊆ c.trace := by
    rw [← hJ, N47_3Fin.trace_part _ ht.1 ht.2 le_rfl]
    exact image_mono (Icc_subset_Icc ht.1 le_rfl)
  have hfin : ((linePiece p e).map f).finish = pole := by
    rw [← hJ, ← h.finish]; exact N47_3Fin.run_part_one c t 1
  have hval : ∀ y ∈ c.trace, y ≠ pole → ∃ w ∈ H, y = pt w := fun y hy hne => by
    obtain ⟨w, hw, rfl⟩ := (h.trace_sub hy).resolve_left hne
    exact ⟨w, hw, rfl⟩
  rcases ofFun_cases (f ∘ (linePiece p e).run) with h1 | h1
  · exfalso
    have h2 : ((linePiece p e).map f).trace = f '' (realPt '' uIcc p e) := by
      rw [← N62_7Fin.Slit.line_trace p e]
      exact h1.trans (image_comp f _ _)
    -- three rational points
    have hlt : min p e < max p e := min_lt_max.2 hpe
    obtain ⟨q₁, a1, a2⟩ := exists_rat_btwn hlt
    obtain ⟨q₂, a3, a4⟩ := exists_rat_btwn a2
    obtain ⟨q₃, a5, a6⟩ := exists_rat_btwn a4
    have m1 : (q₁ : ℝ) ∈ uIoo p e := ⟨a1, a2⟩
    have m2 : (q₂ : ℝ) ∈ uIoo p e := ⟨a1.trans a3, a4⟩
    have m3 : (q₃ : ℝ) ∈ uIoo p e := ⟨(a1.trans a3).trans a5, a6⟩
    have hd : ∀ {u v : ℝ}, u ∈ uIoo p e → v ∈ uIoo p e → u < v → f (realPt u) ≠ f (realPt v) := fun hu hv huv he =>
      huv.ne (Complex.ofReal_injective (OnePoint.coe_injective (hi ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩ he)))
    have hbad : ∀ q : ℚ, (q : ℝ) ∈ uIoo p e → f (realPt q) = pole ∨ f (realPt q) = pt z := fun q hq => by
      by_contra hn
      push Not at hn
      have h3 : f (realPt q) ∈ c.trace := hsub (h2 ▸ ⟨_, ⟨_, uIoo_subset_uIcc_self hq, rfl⟩, rfl⟩)
      obtain ⟨w, hw, h4⟩ := hval _ h3 hn.1
      exact hD w ⟨hw, fun h5 => hn.2 (h5 ▸ h4), Or.inl ⟨q, h4⟩⟩ (h4 ▸ h3)
    have d12 := hd m1 m2 a3
    have d23 := hd m2 m3 a5
    have d13 := hd m1 m3 (a3.trans a5)
    rcases hbad _ m1 with b1 | b1 <;> rcases hbad _ m2 with b2 | b2 <;> rcases hbad _ m3 with b3 | b3 <;>
      first
        | exact d12 (b1.trans b2.symm)
        | exact d23 (b2.trans b3.symm)
        | exact d13 (b1.trans b3.symm)
  · have hj : (linePiece p e).map f = junk := h1
    rw [hj] at hsub hfin ⊢
    have h2 : ∀ w ∈ H, w ≠ z → pt w ∉ junk.trace := fun w hw hwz hm => by
      have h3 := Classical.epsilon_spec (p := fun w : ℂ => w ∈ H ∧ w ≠ z ∧ pt w ∈ junk.trace) ⟨w, hw, hwz, hm⟩
      exact hD _ ⟨h3.1, h3.2.1, Or.inr rfl⟩ (hsub h3.2.2)
    have h3 : junk.trace ⊆ {pole, pt z} := fun y hy => by
      by_contra hn
      rw [mem_insert_iff, mem_singleton_iff, not_or] at hn
      obtain ⟨w, hw, rfl⟩ := hval y (hsub hy) hn.1
      exact h2 w hw (fun h5 => hn.2 (by rw [h5])) hy
    have hp : pole ∈ junk.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hfin⟩
    have h4 : junk.trace.Subsingleton := by
      have h5 : IsPreconnected junk.trace := (isPreconnected_Icc).image _ (continuous_run junk).continuousOn
      by_contra h6
      have h7 := h5.infinite_of_nontrivial (not_subsingleton_iff.1 h6)
      exact h7 ((Set.toFinite _).subset h3)
    exact const_of fun y hy => h4 hy hp

/-- **The seam of a curve which ends at the pole**, for a given chart. -/
theorem seam_iff {c : Curve} (h : Up c) {f : SphereMap} {z : ℂ} (hD : ∀ w ∈ tests f z, pt w ∉ c.trace) (l r : ℝ) : SeamP f l r c = SeamP₀ f l r := by
  funext p
  refine propext ⟨fun ⟨h1, h2⟩ => ⟨h1, fun s => ⟨suffix_const h hD ?_ (h2 s).2 (h2 s).1, (h2 s).2⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun s => ⟨?_, (h2 s).2⟩⟩⟩
  · cases s
    · exact h1.1.ne'
    · exact h1.2.ne
  · rw [(h2 s).1]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [part_one]; exact congrArg _ h.finish⟩

/-- The charts and corners which do not depend on the curve. -/
def fixE : Fin 2 → (ℝ≥0 × SphereMap) × (ℝ × ℝ)
  | 0 => (chartOf (H \ Classical.epsilon (fun _ : Set ℂ => False)), crn (H \ Classical.epsilon (fun _ : Set ℂ => False)) (value pole).re)
  | 1 => (Classical.epsilon fun _ => False, Classical.epsilon fun _ => False)

/-- The possible values of the seam. -/
def seams : Finset ℝ := {Classical.epsilon (SeamP₀ (fixE 0).1.2 (fixE 0).2.1 (fixE 0).2.2), Classical.epsilon (SeamP₀ (fixE 1).1.2 (fixE 1).2.1 (fixE 1).2.2),
  Classical.epsilon fun _ : ℝ => False}

/-- **The seam at the pole**: one of three fixed numbers, if the curve misses countably many fixed points. -/
theorem seam_pole {c : Curve} (h : Up c) {z : ℂ} (hD : ∀ i, ∀ w ∈ tests (fixE i).1.2 z, pt w ∉ c.trace) : N62_5Fin.seamC c ∈ seams := by
  have he : N62_5Fin.endOf c = (value pole).re := by unfold N62_5Fin.endOf; rw [h.finish]
  rcases chart_cases h with h1 | h1 | ⟨h1, h2, h3⟩
  · have h4 : N62_5Fin.seamC c = Classical.epsilon (SeamP₀ (fixE 0).1.2 (fixE 0).2.1 (fixE 0).2.2) := by
      rw [seam_eq, chart_eq, crn_eq, h1, he]
      exact congrArg Classical.epsilon (seam_iff h (hD 0) _ _)
    rw [h4]; simp [seams]
  · have e1 : (fun p : ℝ≥0 × SphereMap => Hy (c.halfCut.exterior 1) p.1 p.2) = fun _ => False := by
      funext p; exact propext ⟨fun hp => h1 ⟨p, hp⟩, False.elim⟩
    have e2 : chartOf (c.halfCut.exterior 1) = (fixE 1).1 := by unfold chartOf; rw [e1]; rfl
    have e3 : crn (c.halfCut.exterior 1) (N62_5Fin.endOf c) = (fixE 1).2 := by
      unfold crn
      show _ = Classical.epsilon fun _ => False
      congr 1
      funext p
      exact propext ⟨fun hp => h1 ⟨_, hp.2.1⟩, False.elim⟩
    have h4 : N62_5Fin.seamC c = Classical.epsilon (SeamP₀ (fixE 1).1.2 (fixE 1).2.1 (fixE 1).2.2) := by
      rw [seam_eq, chart_eq, crn_eq, e2, e3, seam_iff h (hD 1)]
    rw [h4]; simp [seams]
  · have h4 : SeamP c.hydroChart (N62_5Fin.cornersC c).1 (N62_5Fin.cornersC c).2 c = fun _ => False := by
      funext p
      refine propext ⟨fun ⟨a1, a2⟩ => ?_, False.elim⟩
      have key : ∀ s : Side, c.hydroChart (realPt (s.select (N62_5Fin.cornersC c).1 (N62_5Fin.cornersC c).2)) = pole := fun s => by
        obtain ⟨⟨t, ht, hJ⟩, -⟩ := a2 s
        have hc : ContinuousOn c.hydroChart (linePiece p (s.select (N62_5Fin.cornersC c).1 (N62_5Fin.cornersC c).2)).trace := by
          refine ContinuousOn.mono h2 ?_
          rw [N62_7Fin.Slit.line_trace]
          rintro _ ⟨y, -, rfl⟩
          exact pt_mem_closure (by simp)
        have h5 := N62_6Fin.finish_map' hc
        rw [line_end, ← hJ] at h5
        rw [← h5, ← h.finish]
        exact N47_3Fin.run_part_one c t 1
      have := h3 _ _ (key .left) (key .right)
      exact absurd (a1.1.trans a1.2) (by
        show ¬ (N62_5Fin.cornersC c).1 < (N62_5Fin.cornersC c).2
        rw [show (N62_5Fin.cornersC c).1 = (N62_5Fin.cornersC c).2 from this]; exact lt_irrefl _)
    rw [seam_eq, h4]; simp [seams]

end IGBlueprint.Lib.N62_6Fin.QC
