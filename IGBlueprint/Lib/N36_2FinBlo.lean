import IGBlueprint.Lib.N36_2FinCmp
import IGBlueprint.Lib.N10_8FinStp

/-!
# Node 36.2, step `BlockStep`: proof

`blocks_of_cvx`: a curve which visits each component of the rest without interruption has the blocks. `fills_of`: if the end point is
visited at the end only, then the last component is the one at the end point. `blockStep : BlockStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

section Curve

variable {A : Curve}

/-- The curve visits each component of the rest without interruption. -/
def Uni (A : Curve) : Prop := ∀ s ∈ I, s < 1 → ∀ V, IsComp (A.remaining half s) V → Cvx {t : I | A.run t ∈ V}

theorem comp_facts {s : ℝ} (hs : s ∈ I) {V : Set Sph} (hV : IsComp (A.remaining half s) V) :
    IsOpen V ∧ V ⊆ A.remaining half s ∧ V ⊆ half ∧ V.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hV
  exact ⟨(rem_open A hs).connectedComponentIn, connectedComponentIn_subset _ _,
    (connectedComponentIn_subset _ _).trans fun y hy => hy.1, ⟨x, mem_connectedComponentIn hx⟩⟩

theorem comp_lt (hA : A.trace = closure half) {s : ℝ} (hs : s ∈ I) {V : Set Sph} (hV : IsComp (A.remaining half s) V) : s < 1 := by
  obtain ⟨-, h1, -, x, hx⟩ := comp_facts hs hV
  refine lt_of_le_of_ne hs.2 fun e => ?_
  have h2 := h1 hx
  refine h2.2 ?_
  rw [trace_zero A hs, e]
  have : x ∈ A.trace := hA ▸ subset_closure h2.1
  exact this

theorem comp_disj {O V W : Set Sph} (hV : IsComp O V) (hW : IsComp O W) (h : V ≠ W) : Disjoint V W := by
  obtain ⟨x, -, rfl⟩ := hV
  obtain ⟨y, -, rfl⟩ := hW
  exact disjoint_left.2 fun z h1 h2 => h ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)

theorem region_open {V : Set Sph} (hV : IsOpen V) {t : ℝ} (ht : t ∈ A.inRegion V) : ∀ᶠ r in 𝓝 t, r ∈ I → r ∈ A.inRegion V := by
  filter_upwards [(cont A).continuousAt.eventually_mem (hV.mem_nhds ht.2)] with r hr h using ⟨h, hr⟩

theorem ivl_disj {V W : Set Sph} (hV : IsOpen V) (h : Disjoint V W) {a b a' b' : ℝ} (h1 : closure (A.inRegion V) = Icc a b)
    (h2 : closure (A.inRegion W) = Icc a' b') (hb : b ≤ 1) (ha : 0 ≤ a) : Disjoint (Ioo a b) (Ioo a' b') := by
  refine disjoint_left.2 fun t ht ht' => ?_
  obtain ⟨r, ⟨r1, r2⟩, r3⟩ := mem_closure_iff.1 (h1 ▸ Ioo_subset_Icc_self ht) (Ioo a b ∩ Ioo a' b') (isOpen_Ioo.inter isOpen_Ioo)
    ⟨ht, ht'⟩
  have h3 : ∀ᶠ x in 𝓝 r, (x ∈ I → x ∈ A.inRegion V) ∧ x ∈ Ioo a b := (region_open hV r3).and (Ioo_mem_nhds r1.1 r1.2)
  obtain ⟨O, hO, oO, rO⟩ := mem_nhds_iff.1 h3
  obtain ⟨x, hx, hxW⟩ := mem_closure_iff.1 (h2 ▸ Ioo_subset_Icc_self r2) O oO rO
  have := hO hx
  exact disjoint_left.1 h (this.1 ⟨ha.trans this.2.1.le, this.2.2.le.trans hb⟩).2 hxW.2

theorem region_ends {V : Set Sph} (h : (A.inRegion V).Nonempty) : 0 ≤ A.firstIn V ∧ A.lastIn V ≤ 1 :=
  ⟨le_csInf h fun _ ht => ht.1.1, csSup_le h fun _ ht => ht.1.2⟩

theorem blocks_of_cvx (hA : A.trace = closure half) (h : Uni A) : A.blocks half := by
  have key : ∀ s ∈ I, ∀ V, IsComp (A.remaining half s) V → A.singleBlock V := fun s hs V hV => by
    obtain ⟨-, -, h1, h2⟩ := comp_facts hs hV
    exact single_of_cvx (h1.trans (hA ▸ subset_closure)) h2 (h s hs (comp_lt hA hs hV) V hV)
  intro s hs V hV
  refine ⟨key s hs V hV, fun W hW hne => ?_⟩
  obtain ⟨n1, h1, -⟩ := key s hs V hV
  obtain ⟨-, h2, -⟩ := key s hs W hW
  exact ivl_disj (comp_facts hs hV).1 (comp_disj hV hW hne.symm) h1 h2 (region_ends n1).2 (region_ends n1).1

theorem far_nhds {O : Set Sph} (hO : O ∈ 𝓝 pole) : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, r < ‖z‖ → pt z ∈ O := by
  have h3 : Tendsto pt (cocompact ℂ) (𝓝 pole) := by
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
  obtain ⟨r, -, h5⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).eventually_iff.1
    (Metric.cobounded_eq_cocompact (α := ℂ) ▸ h3 hO)
  exact ⟨max r 1, by positivity, fun z hz => h5 (by simpa using (le_max_left _ _).trans_lt hz)⟩

theorem region_lt {V : Set Sph} (hV : IsOpen V) (hn : (A.inRegion V).Nonempty) : A.firstIn V < A.lastIn V := by
  obtain ⟨t, ht⟩ := hn
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (region_open hV ht)
  have hb : BddBelow (A.inRegion V) := bddBelow_Icc.mono fun _ h => h.1
  have ha : BddAbove (A.inRegion V) := bddAbove_Icc.mono fun _ h => h.1
  have h0 := ht.1.1
  have h1 := ht.1.2
  rcases h1.lt_or_eq with h2 | h2
  · set r := min 1 (t + ε/2) with hr
    have h3 : t < r := lt_min h2 (by linarith)
    have h4 : r ≤ t + ε/2 := min_le_right _ _
    have h5 := h (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) ⟨h0.trans h3.le, min_le_left _ _⟩
    exact (csInf_le hb ht).trans_lt (h3.trans_le (le_csSup ha h5))
  · set r := max 0 (t - ε/2) with hr
    have h3 : r < t := max_lt (by linarith) (by linarith)
    have h4 : t - ε/2 ≤ r := le_max_right _ _
    have h5 := h (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) ⟨le_max_left _ _, h3.le.trans h1⟩
    exact (csInf_le hb h5).trans_lt (h3.trans_le (le_csSup ha ht))

theorem fills_of (hA : A.trace = closure half) (h : Uni A) (hf : A.finish = pole) (h1 : A.times pole = {1})
    (hd : ∀ a b : I, a < b → ∃ t, a < t ∧ t < b ∧ A.run t ∈ half) : A.fillsBefore half pole := by
  intro s hs V hV hne
  have hsI : s ∈ I := ⟨hs.1, hs.2.le⟩
  set S := (A.part 0 s).trace with hSd
  have hS : S = A.run '' Icc 0 s := trace_zero A hsI
  have cS : IsCompact S := hS ▸ isCompact_Icc.image (cont A)
  have pS : pole ∉ S := by
    rw [hS]
    rintro ⟨t, ht, e⟩
    have : t ∈ A.times pole := ⟨⟨ht.1, ht.2.trans hsI.2⟩, e⟩
    rw [h1] at this
    exact absurd (mem_singleton_iff.1 this) (ht.2.trans_lt hs.2).ne
  -- the past is bounded
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, r < ‖z‖ → pt z ∈ Sᶜ := far_nhds (cS.isClosed.isOpen_compl.mem_nhds pS)
  set Q : Set Sph := pt '' {z : ℂ | 0 < z.im ∧ r < ‖z‖} with hQ
  have cQ : IsPreconnected Q := (N10_8Fin.conn_out r0).image _ OnePoint.continuous_coe.continuousOn
  have sQ : Q ⊆ half \ S := by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.1, rfl⟩, hr z hz.2⟩
  have nQ : ∀ O ∈ 𝓝 pole, ∃ z : ℂ, r < ‖z‖ ∧ pt z ∈ O ∧ 0 < z.im := by
    intro O hO
    obtain ⟨r', h2, h3⟩ := far_nhds hO
    have h4 : ‖((r + r' : ℝ) : ℂ) * Complex.I‖ = r + r' := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨((r + r' : ℝ) : ℂ) * Complex.I, by rw [h4]; linarith, h3 _ (by rw [h4]; linarith), ?_⟩
    simp
    positivity
  obtain ⟨z₀, h2, -, h3⟩ := nQ univ univ_mem
  have h0 : pt z₀ ∈ Q := ⟨z₀, ⟨h3, h2⟩, rfl⟩
  set V₀ := connectedComponentIn (half \ S) (pt z₀) with hV₀
  have sV₀ : Q ⊆ V₀ := cQ.subset_connectedComponentIn h0 sQ
  have h4 : pt '' {z : ℂ | r < ‖z‖} ∪ {pole} ∈ 𝓝 pole := by
    have h5 : IsClosed (pt '' Metric.closedBall 0 r) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    refine mem_of_superset (h5.isOpen_compl.mem_nhds fun ⟨w, _, e⟩ => OnePoint.coe_ne_infty _ e) fun x hx => ?_
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w => exact Or.inl ⟨w, not_le.1 fun hn => hx ⟨w, by simpa using hn, rfl⟩, rfl⟩
  have near : ∀ x, pole ∈ closure (connectedComponentIn (half \ S) x) → connectedComponentIn (half \ S) x = V₀ := by
    intro x hx
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hx _ h4
    have h5 : y ∈ Q := by
      obtain ⟨w, hw, rfl⟩ := (connectedComponentIn_subset _ _ hy').1
      rcases hy with ⟨w', hw', e⟩ | e
      · exact ⟨w, ⟨hw, OnePoint.coe_injective e ▸ hw'⟩, rfl⟩
      · exact absurd e (OnePoint.coe_ne_infty _)
    exact (connectedComponentIn_eq hy').trans (connectedComponentIn_eq (sV₀ h5)).symm
  have hsv : A.survivor half pole s = V₀ := by
    unfold Curve.survivor activeRegion
    rw [ite_eq_right pS]
    ext x
    constructor
    · rintro ⟨h4, h5⟩
      rw [← near x h5]; exact mem_connectedComponentIn h4
    · intro h4
      refine ⟨connectedComponentIn_subset _ _ h4, ?_⟩
      rw [← connectedComponentIn_eq h4]
      refine mem_closure_iff_nhds.2 fun O hO => ?_
      obtain ⟨z, h5, h6, h7⟩ := nQ O hO
      exact ⟨pt z, h6, sV₀ ⟨z, ⟨h7, h5⟩, rfl⟩⟩
  rw [hsv] at hne ⊢
  have hV₀c : IsComp (A.remaining half s) V₀ := ⟨pt z₀, sQ h0, rfl⟩
  obtain ⟨hB, hB'⟩ := blocks_of_cvx hA h s hsI V hV
  obtain ⟨hC, -⟩ := blocks_of_cvx hA h s hsI V₀ hV₀c
  have hdj := hB' V₀ hV₀c hne.symm
  have hlast : A.lastIn V₀ = 1 := by
    refine le_antisymm (region_ends hC.1).2 (le_of_forall_lt fun a ha => ?_)
    have h5 : A.run 1 = pole := hf
    have h6 : ∀ᶠ t in 𝓝 (1:ℝ), A.run t ∈ pt '' {z : ℂ | r < ‖z‖} ∪ {pole} :=
      (cont A).continuousAt.eventually_mem (by rw [h5]; exact h4)
    obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff.1 h6
    have h8 : max 0 (max a (1 - ε)) < 1 := max_lt one_pos (max_lt ha (by linarith))
    obtain ⟨t, t1, t2, w, hw, e⟩ := hd ⟨max 0 (max a (1 - ε)), le_max_left _ _, h8.le⟩ 1 h8
    have t1 : max 0 (max a (1 - ε)) < (t : ℝ) := t1
    have t2 : (t : ℝ) < 1 := t2
    have t3 : 1 - ε < t := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt t1
    have t4 : a < t := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt t1
    have h9 : A.run t ∈ V₀ := by
      rcases h7 (y := (t:ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) with ⟨w', hw', e'⟩ | e'
      · exact sV₀ ⟨w', ⟨OnePoint.coe_injective (e.trans e'.symm) ▸ hw, hw'⟩, e'⟩
      · exact absurd (e.trans e') (OnePoint.coe_ne_infty _)
    exact t4.trans_le (le_csSup (bddAbove_Icc.mono fun _ h => h.1) ⟨t.2, h9⟩)
  have hlt : A.firstIn V < A.lastIn V := region_lt (comp_facts hsI hV).1 hB.1
  have hlt' : A.firstIn V₀ < A.lastIn V₀ := region_lt (comp_facts hsI hV₀c).1 hC.1
  by_contra hn
  have h4 : max (A.firstIn V) (A.firstIn V₀) < min (A.lastIn V) (A.lastIn V₀) :=
    max_lt (lt_min hlt (by rw [hlast]; exact hlt.trans_le (region_ends hB.1).2)) (lt_min (not_le.1 hn) hlt')
  obtain ⟨t, h5, h6⟩ := exists_between h4
  exact disjoint_left.1 hdj ⟨(le_max_left _ _).trans_lt h5, h6.trans_le (min_le_left _ _)⟩
    ⟨(le_max_right _ _).trans_lt h5, h6.trans_le (min_le_right _ _)⟩

end Curve

/-- **The blocks of the disks.** -/
theorem blockStep : BlockStep := by
  intro k u q L R c _ hS G i l h0
  have hl := h0.1
  obtain ⟨g, K⟩ := link G hl
  have hu := (disk_data G hl).1.1
  have hU : Uni (tvl c q i l) := fun s hs h1 V hV => cvx_comp hS G hl K hu hs h1 hV
  refine ⟨⟨K.start, K.finish, K.trace, blocks_of_cvx K.trace hU, fun h => fills_of K.trace hU K.finish h fun a b => K.dns⟩,
    fun h => ?_, fun m y h => ⟨later hS G hl (at_mem h K), mark_once hS G hl K h, fun y' h' => mark_uniq K h h'⟩,
    fun m n y y' h h' => mark_order hS G hl K h h', mark_dense hS K hu, mark_times G K⟩
  exact ((G.one h i).2 l hl).2.2.2.2

end IGBlueprint.Lib.N36_2Fin
