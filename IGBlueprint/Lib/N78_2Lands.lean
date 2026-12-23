import IGBlueprint.Curves
import IGBlueprint.Geometry
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.CurveBorel

/-! 78.2: the landing event is measurable. The end flanks may be any subset of two lines. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.QLands
open IGBlueprint

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := IGBlueprint.Lib.CurveBorel.sphMetric

theorem continuous_run' (A : Curve) : Continuous A.run := by
  have e : A.run = IccExtend zero_le_one (fun u : unitInterval => A.rep u) := by
    funext t
    unfold Curve.run IccExtend
    simp only [Function.comp]
    by_cases h : t ∈ unitInterval
    · rw [dif_pos h, projIcc_of_mem zero_le_one h]
    · rw [dif_neg h]
      by_cases h0 : t < 0
      · rw [if_pos h0, projIcc_of_le_left zero_le_one h0.le]
        rfl
      · have h1 : 1 ≤ t := by
          by_contra h1
          exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
        rw [if_neg h0, projIcc_of_right_le zero_le_one h1]
        rfl
  rw [e]
  exact (map_continuous _).Icc_extend'

theorem ordConnected_sigmaCompact {S : Set ℝ} (hS : S.OrdConnected) : IsSigmaCompact S := by
  set D : Set ℝ := range (fun q : ℚ => (q : ℝ)) ∪ {sInf S, sSup S} with hD
  have hDc : D.Countable := (countable_range _).union ((countable_singleton _).insert _)
  set P : Set (ℝ × ℝ) := {p | p ∈ D ×ˢ D ∧ p.1 ∈ S ∧ p.2 ∈ S} with hP
  have hPc : P.Countable := (hDc.prod hDc).mono fun p hp => hp.1
  have e : S = ⋃ p ∈ P, Icc p.1 p.2 := by
    apply Subset.antisymm
    · intro x hx
      have lo : ∃ a ∈ D, a ∈ S ∧ a ≤ x := by
        by_cases h : ∃ y ∈ S, y < x
        · obtain ⟨y, hy, hyx⟩ := h
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn hyx
          exact ⟨q, Or.inl ⟨q, rfl⟩, hS.out hy hx ⟨h1.le, h2.le⟩, h2.le⟩
        · push Not at h
          have : sInf S = x := IsLeast.csInf_eq ⟨hx, h⟩
          exact ⟨x, Or.inr (Or.inl this.symm), hx, le_rfl⟩
      have hi : ∃ b ∈ D, b ∈ S ∧ x ≤ b := by
        by_cases h : ∃ y ∈ S, x < y
        · obtain ⟨y, hy, hxy⟩ := h
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
          exact ⟨q, Or.inl ⟨q, rfl⟩, hS.out hx hy ⟨h1.le, h2.le⟩, h1.le⟩
        · push Not at h
          have : sSup S = x := IsGreatest.csSup_eq ⟨hx, h⟩
          exact ⟨x, Or.inr (Or.inr this.symm), hx, le_rfl⟩
      obtain ⟨a, haD, haS, hax⟩ := lo
      obtain ⟨b, hbD, hbS, hxb⟩ := hi
      exact mem_biUnion (x := (a, b)) ⟨⟨haD, hbD⟩, haS, hbS⟩ ⟨hax, hxb⟩
    · exact iUnion₂_subset fun p hp => hS.out hp.2.1 hp.2.2
  rw [e]
  exact isSigmaCompact_biUnion hPc fun p _ => isCompact_Icc.isSigmaCompact

theorem measurableSet_disjoint_window {a b : ℝ} (hab : a ≤ b) {K : Set Sph} (hK : IsCompact K) :
    MeasurableSet {A : Curve | Disjoint (A.run '' Icc a b) K} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hrun : ∀ s : ℝ, Measurable fun c : Curve => c.run s := fun s => IGBlueprint.Lib.N1_1.measurable_run s
  set T : Set ℝ := insert a (insert b (range (fun q : ℚ => (q : ℝ)) ∩ Icc a b)) with hT
  have hTc : T.Countable := (((countable_range _).mono inter_subset_left).insert _).insert _
  have hTI : T ⊆ Icc a b :=
    insert_subset (left_mem_Icc.2 hab) (insert_subset (right_mem_Icc.2 hab) inter_subset_right)
  have hcl : Icc a b ⊆ closure T := by
    rcases hab.lt_or_eq with h | h
    · have h1 : Ioo a b ⊆ closure (Ioo a b ∩ range (fun q : ℚ => (q : ℝ))) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h2 : Ioo a b ∩ range (fun q : ℚ => (q : ℝ)) ⊆ T := fun x hx =>
        Or.inr (Or.inr ⟨hx.2, Ioo_subset_Icc_self hx.1⟩)
      rw [← closure_Ioo h.ne]
      exact closure_minimal (h1.trans (closure_mono h2)) isClosed_closure
    · subst h
      rw [Icc_self]
      exact singleton_subset_iff.2 (subset_closure (mem_insert _ _))
  have e : {A : Curve | Disjoint (A.run '' Icc a b) K} =
      ⋃ m : ℕ, ⋂ s ∈ T, {A : Curve | 1 / ((m : ℝ) + 1) ≤ infDist (A.run s) K} := by
    ext A
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨x, hx, hm⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn (nonempty_Icc.2 hab)
        ((continuous_infDist_pt K).comp (continuous_run' A)).continuousOn
      have hpos : 0 < infDist (A.run x) K :=
        (hK.isClosed.notMem_iff_infDist_pos hne).1 (Set.disjoint_left.1 h (mem_image_of_mem _ hx))
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hpos
      exact ⟨m, fun s hs => hm'.le.trans (hm (hTI hs))⟩
    · rintro ⟨m, hm⟩
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hxK
      have h1 : closure T ⊆ {s | 1 / ((m : ℝ) + 1) ≤ infDist (A.run s) K} :=
        closure_minimal hm (isClosed_le continuous_const ((continuous_infDist_pt K).comp (continuous_run' A)))
      have h2 : 1 / ((m : ℝ) + 1) ≤ infDist (A.run x) K := h1 (hcl hx)
      rw [infDist_zero_of_mem hxK] at h2
      exact absurd h2 (not_le.2 (by positivity))
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.biInter hTc fun s _ =>
    measurableSet_le measurable_const ((continuous_infDist_pt K).measurable.comp (hrun s))

theorem measurableSet_disjoint_windows {ι : Type} [Countable ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {S : Set ℝ} (hS : S = ⋃ i, Icc (a i) (b i)) {Z : Set Sph} (hZ : IsSigmaCompact Z) :
    MeasurableSet {A : Curve | Disjoint (A.run '' S) Z} := by
  obtain ⟨K, hK, rfl⟩ := hZ
  have e : {A : Curve | Disjoint (A.run '' S) (⋃ n, K n)} =
      ⋂ n, ⋂ i, {A : Curve | Disjoint (A.run '' Icc (a i) (b i)) (K n)} := by
    ext A
    simp only [hS, image_iUnion, disjoint_iUnion_left, disjoint_iUnion_right, mem_setOf_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => measurableSet_disjoint_window (hab i) (hK n)

theorem Ioo_windows : Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.2 hx.2))
    have h3 : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    refine ⟨n, ?_, ?_⟩
    · linarith [min_le_left x (1 - x)]
    · linarith [min_le_right x (1 - x)]
  · rintro ⟨n, hn⟩
    have : 0 < 1 / ((n : ℝ) + 3) := by positivity
    exact ⟨this.trans_le hn.1, by linarith [hn.2]⟩

theorem Ico_windows : Ico (0 : ℝ) 1 = ⋃ n : ℕ, Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx.2)
    exact ⟨n, hx.1, by linarith⟩
  · rintro ⟨n, hn⟩
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨hn.1, by linarith [hn.2]⟩

theorem one_div_window (n : ℕ) : 1 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) := by
  have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by positivity) (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  linarith

theorem measurableSet_openTrace_sub {C : Set Sph} (hC : IsClosed C) :
    MeasurableSet {A : Curve | A.openTrace ⊆ C} := by
  have e : {A : Curve | A.openTrace ⊆ C} =
      ⋂ s ∈ range (fun q : ℚ => (q : ℝ)) ∩ Ioo (0 : ℝ) 1, {A : Curve | A.run s ∈ C} := by
    ext A
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · exact fun h s hs => h (mem_image_of_mem _ hs.2)
    · rintro h _ ⟨x, hx, rfl⟩
      have h1 : Ioo (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h2 : closure (Ioo (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))) ⊆ A.run ⁻¹' C :=
        closure_minimal (fun s hs => h s ⟨hs.2, hs.1⟩) (hC.preimage (continuous_run' A))
      exact h2 (h1 hx)
  rw [e]
  exact MeasurableSet.biInter ((countable_range _).mono inter_subset_left) fun s _ =>
    (IGBlueprint.Lib.N1_1.measurable_run s) hC.measurableSet

theorem line_sigmaCompact (m : ℝ) : IsSigmaCompact (pt '' {z : ℂ | z.re = m}) := by
  have e : {z : ℂ | z.re = m} = ⋃ n : ℕ, {z : ℂ | z.re = m} ∩ closedBall 0 n := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [e, image_iUnion]
  refine isSigmaCompact_iUnion _ fun n => ?_
  refine (IsCompact.image ?_ OnePoint.continuous_coe).isSigmaCompact
  exact (isCompact_closedBall (0 : ℂ) n).inter_left (isClosed_eq Complex.continuous_re continuous_const)

/-- The event of landing, for flanks which are an arbitrary subset of the two lines `re = 0` and `re = m`. -/
theorem measurableSet_landing {m : ℝ} {z0 : Sph} {V W F J E : Set Sph} (hE : E = pt '' {z : ℂ | z.re = m})
    (hV : IsOpen V) (hW : IsOpen W) (hVW : V ⊆ W) (hVF : closure V \ F ⊆ W) (hFW : Disjoint F W)
    (hFR : F ⊆ pt '' {z : ℂ | z.re = 0} ∪ E) (hz0 : z0 ∈ closure V) (hJm : MeasurableSet J) (hJE : J ⊆ E) :
    MeasurableSet {A : Curve | A.start = z0 ∧ A.openTrace ⊆ V ∪ F ∧
      (A.finish ∈ J ∧ J ⊆ E ∧ A.firstTime E = 1)} := by
  have hEs : IsSigmaCompact E := hE ▸ line_sigmaCompact m
  set ℓ : ℝ → Sph := fun y => pt ((y : ℂ) * Complex.I) with hℓ
  have hℓc : Continuous ℓ := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
  have hℓR : range ℓ = pt '' {z : ℂ | z.re = 0} := by
    apply Subset.antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, by simp, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨z.im, ?_⟩
      have hz' : z.re = 0 := hz
      have : (z.im : ℂ) * Complex.I = z := by apply Complex.ext <;> simp [hz']
      show pt _ = pt z
      rw [this]
  have hpole : pole ∉ F := by
    intro h
    rcases hFR h with ⟨z, -, hz⟩ | h1
    · exact OnePoint.coe_ne_infty z hz
    · rw [hE] at h1
      obtain ⟨z, -, hz⟩ := h1
      exact OnePoint.coe_ne_infty z hz
  set C := closure V with hC
  set G : Set ℝ := (ℓ ⁻¹' C)ᶜ with hG
  have hGo : IsOpen G := (isClosed_closure.preimage hℓc).isOpen_compl
  set F0 : Set ℝ := ℓ ⁻¹' F with hF0
  set P : ℝ → Prop := fun y => ∀ y', y ≤ y' → Icc y y' ⊆ G → y' ∈ F0 with hP
  set Q : ℝ → Prop := fun y => ∀ y', y' ≤ y → Icc y' y ⊆ G → y' ∈ F0 with hQ
  set M : Set ℝ := {y | y ∈ G ∧ ¬ P y ∧ ¬ Q y} with hM
  have hMs : IsSigmaCompact M := by
    have e : M = ⋃ q ∈ {q : ℚ | (q : ℝ) ∈ G}, M ∩ connectedComponentIn G (q : ℝ) := by
      apply Subset.antisymm
      · intro y hy
        have hyc : y ∈ connectedComponentIn G y := mem_connectedComponentIn hy.1
        obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) ∈ connectedComponentIn G y :=
          Rat.denseRange_cast.exists_mem_open (hGo.connectedComponentIn) ⟨y, hyc⟩
        have hqG : (q : ℝ) ∈ G := connectedComponentIn_subset G y hq
        refine mem_biUnion (x := q) hqG ⟨hy, ?_⟩
        rw [← connectedComponentIn_eq hq]
        exact hyc
      · exact iUnion₂_subset fun q _ => inter_subset_left
    rw [e]
    refine isSigmaCompact_biUnion (to_countable _) fun q _ => ordConnected_sigmaCompact ⟨?_⟩
    rintro a ⟨ha, hac⟩ b ⟨hb, hbc⟩ x hx
    have hcc : (connectedComponentIn G (q : ℝ)).OrdConnected := isPreconnected_connectedComponentIn.ordConnected
    have hxc := hcc.out hac hbc hx
    have hxG := connectedComponentIn_subset _ _ hxc
    have hsub : ∀ u ∈ connectedComponentIn G (q : ℝ), ∀ v ∈ connectedComponentIn G (q : ℝ), Icc u v ⊆ G :=
      fun u hu v hv => (hcc.out hu hv).trans (connectedComponentIn_subset _ _)
    refine ⟨⟨hxG, fun h => hb.2.1 fun y' hy' hI => ?_, fun h => ha.2.2 fun y' hy' hI => ?_⟩, hxc⟩
    · refine h y' (hx.2.trans hy') fun z hz => ?_
      rcases le_total z b with h1 | h1
      · exact hsub x hxc b hbc ⟨hz.1, h1⟩
      · exact hI ⟨h1, hz.2⟩
    · refine h y' (hy'.trans hx.1) fun z hz => ?_
      rcases le_total a z with h1 | h1
      · exact hsub a hac x hxc ⟨h1, hz.2⟩
      · exact hI ⟨hz.1, h1⟩
  set K : Set Sph := C ∪ (range ℓ ∪ {pole}) with hK
  have hKc : IsClosed K := by
    have h1 : IsClosed (range ℓ ∪ {pole}) := by
      have e : range ℓ ∪ {pole} = (pt '' {z : ℂ | z.re ≠ 0})ᶜ := by
        rw [hℓR]
        ext p
        induction p using OnePoint.rec with
        | infty =>
          refine iff_of_true (Or.inr rfl) ?_
          rintro ⟨z, -, hz⟩
          exact OnePoint.coe_ne_infty z hz
        | coe z =>
          constructor
          · rintro (⟨w, hw, h⟩ | h)
            · rintro ⟨v, hv, h'⟩
              have e1 := OnePoint.coe_injective h
              have e2 := OnePoint.coe_injective h'
              exact hv (by rw [e2, ← e1]; exact hw)
            · exact absurd h (OnePoint.coe_ne_infty z)
          · intro h
            refine Or.inl ⟨z, ?_, rfl⟩
            by_contra h0
            exact h ⟨z, h0, rfl⟩
      rw [e]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_ne_fun Complex.continuous_re continuous_const)).isClosed_compl
    exact isClosed_closure.union h1
  set Z : Set Sph := (W ∩ Vᶜ) ∪ ℓ '' M ∪ ({pole} \ C) with hZ
  have hZs : IsSigmaCompact Z := by
    have s1 : IsSigmaCompact (W ∩ Vᶜ) := by
      have h1 : IsSigmaCompact W := by
        obtain ⟨T, hTc, -, hTe⟩ : ∃ T : ℕ → Set Sph, (∀ n, IsClosed (T n)) ∧ Monotone T ∧ ⋃ n, T n = W := by
          obtain ⟨T, h1, -, h2, h3⟩ := hW.exists_iUnion_isClosed
          exact ⟨T, h1, h3, h2⟩
        rw [← hTe]
        exact isSigmaCompact_iUnion _ fun n => (hTc n).isCompact.isSigmaCompact
      obtain ⟨T, hT, rfl⟩ := h1
      rw [iUnion_inter]
      exact isSigmaCompact_iUnion _ fun n => ((hT n).inter_right hV.isClosed_compl).isSigmaCompact
    have s2 : IsSigmaCompact (ℓ '' M) := hMs.image hℓc
    have s3 : IsSigmaCompact ({pole} \ C : Set Sph) :=
      ((subsingleton_singleton.anti sdiff_subset : ({pole} \ C : Set Sph).Subsingleton).finite.isCompact).isSigmaCompact
    have un : ∀ X Y : Set Sph, IsSigmaCompact X → IsSigmaCompact Y → IsSigmaCompact (X ∪ Y) := by
      intro X Y hX hY
      rw [union_eq_iUnion]
      exact isSigmaCompact_iUnion _ fun b => by cases b <;> assumption
    exact un _ _ (un _ _ s1 s2) s3
  -- the event in measurable form
  have key : ∀ A : Curve, A.start = z0 → Disjoint (A.openTrace) E →
      (A.openTrace ⊆ V ∪ F ↔ Disjoint A.openTrace Z ∧ A.openTrace ⊆ K) := by
    intro A hA hAE
    constructor
    · intro h
      refine ⟨Set.disjoint_left.2 ?_, fun x hx => ?_⟩
      swap
      · rcases h hx with h1 | h1
        · exact Or.inl (subset_closure h1)
        · rcases hFR h1 with h2 | h2
          · exact Or.inr (Or.inl (hℓR ▸ h2))
          · exact absurd h2 (Set.disjoint_left.1 hAE hx)
      rintro x hx ((⟨hxW, hxV⟩ | ⟨y, hy, rfl⟩) | ⟨hxp, hxC⟩)
      · rcases h hx with h1 | h1
        · exact hxV h1
        · exact Set.disjoint_left.1 hFW h1 hxW
      · obtain ⟨t, ht, hty⟩ := hx
        have hyC : ℓ y ∉ C := hy.1
        have hrun := continuous_run' A
        set S : Set ℝ := Icc 0 t ∩ A.run ⁻¹' C with hS
        have hSc : IsClosed S := isClosed_Icc.inter (isClosed_closure.preimage hrun)
        have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 ht.1.le, by
          show A.run 0 ∈ C
          have : A.run 0 = z0 := hA
          rw [this]
          exact hz0⟩
        have hSb : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
        set α := sSup S with hα
        have hαS : α ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
        have hαt : α < t := lt_of_le_of_ne hαS.1.2 fun e => by
          have h1 : A.run α ∈ C := hαS.2
          rw [e, hty] at h1
          exact hyC h1
        have hout : ∀ s ∈ Ioc α t, A.run s ∉ C := fun s hs hc =>
          not_le.2 hs.1 (le_csSup hSb ⟨⟨hαS.1.1.trans hs.1.le, hs.2⟩, hc⟩)
        set Y : ℝ → ℝ := fun s => (value (A.run s)).im with hY
        have hval : ∀ y0 : ℝ, value (ℓ y0) = (y0 : ℂ) * Complex.I := fun y0 => rfl
        have hYs : ∀ s ∈ Ioc α t, ℓ (Y s) = A.run s ∧ Y s ∈ F0 ∧ Y s ∈ G := by
          intro s hs
          have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hαS.1.1.trans_lt hs.1, hs.2.trans_lt ht.2⟩
          have hso : A.run s ∈ A.openTrace := mem_image_of_mem _ hsI
          have hsF : A.run s ∈ F := by
            rcases h hso with h1 | h1
            · exact absurd (subset_closure h1) (hout s hs)
            · exact h1
          have hsR : A.run s ∈ range ℓ := by
            rcases hFR hsF with h2 | h2
            · exact hℓR ▸ h2
            · exact absurd h2 (Set.disjoint_left.1 hAE hso)
          obtain ⟨y0, hy0⟩ := hsR
          have e1 : Y s = y0 := by
            simp only [hY, ← hy0, hval]
            simp
          rw [e1]
          refine ⟨hy0, ?_, ?_⟩
          · show ℓ y0 ∈ F
            rw [hy0]
            exact hsF
          · show ℓ y0 ∉ C
            rw [hy0]
            exact hout s hs
        have hYc : ContinuousOn Y (Ioc α t) := by
          intro s hs
          have hne : A.run s ≠ pole := by
            rw [← (hYs s hs).1]
            exact OnePoint.coe_ne_infty _
          obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
          have hv : ContinuousAt value (A.run s) := by
            rw [← hw]
            exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
          exact (Complex.continuous_im.continuousAt.comp (hv.comp hrun.continuousAt)).continuousWithinAt
        have htI : t ∈ Ioc α t := ⟨hαt, le_rfl⟩
        have hYt : Y t = y := by
          simp only [hY, hty, hval]
          simp
        obtain ⟨y1, h1, h1G, h1F⟩ : ∃ y1, y ≤ y1 ∧ Icc y y1 ⊆ G ∧ y1 ∉ F0 := by
          have := hy.2.1
          simp only [hP, not_forall] at this
          obtain ⟨y1, a, b, c⟩ := this
          exact ⟨y1, a, b, c⟩
        obtain ⟨y2, h2, h2G, h2F⟩ : ∃ y2, y2 ≤ y ∧ Icc y2 y ⊆ G ∧ y2 ∉ F0 := by
          have := hy.2.2
          simp only [hQ, not_forall] at this
          obtain ⟨y2, a, b, c⟩ := this
          exact ⟨y2, a, b, c⟩
        have hbox : ∀ s ∈ Ioc α t, Y s ∈ Icc y2 y1 := by
          intro s hs
          have hsub : Icc s t ⊆ Ioc α t := fun u hu => ⟨hs.1.trans_le hu.1, hu.2⟩
          have hcont := hYc.mono hsub
          constructor
          · by_contra hlt
            have hm : y2 ∈ Icc (Y s) (Y t) := ⟨(not_le.1 hlt).le, hYt ▸ h2⟩
            obtain ⟨u, hu, e⟩ := intermediate_value_Icc hs.2 hcont hm
            exact h2F (e ▸ (hYs u (hsub hu)).2.1)
          · by_contra hlt
            have hm : y1 ∈ Icc (Y t) (Y s) := ⟨hYt ▸ h1, (not_le.1 hlt).le⟩
            obtain ⟨u, hu, e⟩ := intermediate_value_Icc' hs.2 hcont hm
            exact h1F (e ▸ (hYs u (hsub hu)).2.1)
        set sn : ℕ → ℝ := fun n => α + (t - α) / ((n : ℝ) + 1) with hsn
        have hsnI : ∀ n, sn n ∈ Ioc α t := by
          intro n
          have h3 : 0 < t - α := sub_pos.2 hαt
          have h4 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          have h5 : (t - α) / ((n : ℝ) + 1) ≤ t - α := div_le_self h3.le h4
          have h6 : 0 < (t - α) / ((n : ℝ) + 1) := div_pos h3 (by positivity)
          constructor <;> simp only [hsn] <;> linarith
        have hsnlim : Tendsto sn atTop (𝓝 α) := by
          have h3 : Tendsto (fun n : ℕ => (t - α) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          simpa using h3.const_add α
        obtain ⟨ys, hys, φ, hφ, hlim⟩ := (isCompact_Icc (a := y2) (b := y1)).tendsto_subseq
          (x := fun n => Y (sn n)) fun n => hbox _ (hsnI n)
        have hysG : ys ∈ G := by
          rcases le_total ys y with h3 | h3
          · exact h2G ⟨hys.1, h3⟩
          · exact h1G ⟨h3, hys.2⟩
        have e1 : Tendsto (fun n => ℓ (Y (sn (φ n)))) atTop (𝓝 (ℓ ys)) := (hℓc.tendsto ys).comp hlim
        have e2 : Tendsto (fun n => ℓ (Y (sn (φ n)))) atTop (𝓝 (A.run α)) := by
          refine ((hrun.tendsto α).comp (hsnlim.comp hφ.tendsto_atTop)).congr fun n => ?_
          exact (hYs _ (hsnI (φ n))).1.symm
        have e3 := tendsto_nhds_unique e1 e2
        exact hysG (show ℓ ys ∈ C from e3 ▸ hαS.2)
      · have hp : x = pole := hxp
        rcases h hx with h1 | h1
        · exact hxC (subset_closure h1)
        · exact hpole (hp ▸ h1)
    · rintro ⟨hZd, hKs⟩ x hx
      by_cases hxW : x ∈ W
      · exact Or.inl (by_contra fun hxV => Set.disjoint_left.1 hZd hx (Or.inl (Or.inl ⟨hxW, hxV⟩)))
      by_cases hxC : x ∈ C
      · exact Or.inr (by_contra fun hxF => hxW (hVF ⟨hxC, hxF⟩))
      rcases hKs hx with h1 | ⟨y, rfl⟩ | h1
      · exact absurd h1 hxC
      · have hyG : y ∈ G := hxC
        have hyM : y ∉ M := fun h => Set.disjoint_left.1 hZd hx (Or.inl (Or.inr (mem_image_of_mem _ h)))
        refine Or.inr ?_
        by_cases hPy : P y
        · exact hPy y le_rfl (by rw [Icc_self]; exact singleton_subset_iff.2 hyG)
        by_cases hQy : Q y
        · exact hQy y le_rfl (by rw [Icc_self]; exact singleton_subset_iff.2 hyG)
        exact (hyM ⟨hyG, hPy, hQy⟩).elim
      · exact (Set.disjoint_left.1 hZd hx (Or.inr ⟨h1, hxC⟩)).elim
  have hfirst : ∀ A : Curve, A.firstTime E = 1 ↔ Disjoint (A.run '' Ico 0 1) E := by
    intro A
    have hbdd : BddBelow (insert 1 {t ∈ unitInterval | A.run t ∈ E}) :=
      ⟨0, fun x hx => by
        rcases hx with rfl | hx
        · exact zero_le_one
        · exact hx.1.1⟩
    constructor
    · intro h
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hsE
      have h1 : A.firstTime E ≤ s := csInf_le hbdd (mem_insert_of_mem _ ⟨⟨hs.1, hs.2.le⟩, hsE⟩)
      rw [h] at h1
      exact absurd hs.2 (not_lt.2 h1)
    · intro h
      refine le_antisymm (csInf_le hbdd (mem_insert _ _)) (le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_)
      rcases hs with rfl | hs
      · exact le_rfl
      · by_contra h1
        exact Set.disjoint_left.1 h (mem_image_of_mem _ ⟨hs.1.1, not_le.1 h1⟩) hs.2
  have e : {A : Curve | A.start = z0 ∧ A.openTrace ⊆ V ∪ F ∧ (A.finish ∈ J ∧ J ⊆ E ∧ A.firstTime E = 1)} =
      {A | A.start = z0} ∩ {A | A.finish ∈ J} ∩ {A | Disjoint (A.run '' Ico 0 1) E} ∩
        {A | Disjoint (A.run '' Ioo 0 1) Z} ∩ {A | A.openTrace ⊆ K} := by
    ext A
    have ho : Disjoint (A.run '' Ico 0 1) E → Disjoint A.openTrace E := fun h =>
      h.mono_left (image_mono Ioo_subset_Ico_self)
    constructor
    · rintro ⟨h1, h2, h3, -, h5⟩
      have h6 := (hfirst A).1 h5
      have h7 := (key A h1 (ho h6)).1 h2
      exact ⟨⟨⟨⟨h1, h3⟩, h6⟩, h7.1⟩, h7.2⟩
    · rintro ⟨⟨⟨⟨h1, h3⟩, h6⟩, h7⟩, h8⟩
      exact ⟨h1, (key A h1 (ho h6)).2 ⟨h7, h8⟩, h3, hJE, (hfirst A).2 h6⟩
  rw [e]
  refine ((((?_ : MeasurableSet {A : Curve | A.start = z0}).inter ?_).inter ?_).inter ?_).inter
    (measurableSet_openTrace_sub hKc)
  · exact (IGBlueprint.Lib.N1_1.measurable_run 0) (measurableSet_singleton z0)
  · exact (IGBlueprint.Lib.N1_1.measurable_run 1) hJm
  · exact measurableSet_disjoint_windows (fun n => by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      linarith) Ico_windows hEs
  · exact measurableSet_disjoint_windows one_div_window Ioo_windows hZs

end IGBlueprint.QLands
