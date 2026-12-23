import IGBlueprint.Lib.N48_4FinCat

/-!
# Node 48.4: the sheet of the strip path

`sheet_uniq`: the sheet of the lift which is the concatenation is the only one on which the lift contains both walls. `near_iff`: this is a
property of countably many times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap

variable {S f : ℝ → ℂ} {K : ℝ} {p : Seed} {d : Walls} {X : Curve}

theorem strip_log (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) :
    (strip S).onLog = range S := by
  show packed ⁻¹' (strip S).trace = _
  have h0 : (strip S).trace = (fun u => pt (stp S u)) '' Icc 0 1 :=
    N5_2.trace_ofFun (OnePoint.continuous_coe.comp_continuousOn (stp_cont cS top bot))
  rw [h0]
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

/-- The boundary of a component of the complement of a closed set is in the set. -/
theorem frontier_comp {A U : Set ℂ} (hA : IsClosed A) (hU : IsComp Aᶜ U) : frontier U ⊆ A := by
  intro z hz
  by_contra hn
  obtain ⟨w, hw, rfl⟩ := hU
  have hoU : IsOpen (connectedComponentIn Aᶜ w) := hA.isOpen_compl.connectedComponentIn
  have hoV : IsOpen (connectedComponentIn Aᶜ z) := hA.isOpen_compl.connectedComponentIn
  have hzV := mem_connectedComponentIn (show z ∈ Aᶜ from hn)
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz.1 _ hoV hzV
  have e : connectedComponentIn Aᶜ w = connectedComponentIn Aᶜ z :=
    (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm
  rw [hoU.frontier_eq] at hz
  exact hz.2 (e ▸ hzV)

/-- The walls are on the strip path, which does not cross them. -/
theorem walls_on (h : sectorFrontiers p d X) (hX : IsClosed X.onLog) :
    range (wallLines p d).1.pos ⊆ X.onLog ∧ range (wallLines p d).2.pos ⊆ X.onLog ∧
      Disjoint (downSet (wallLines p d).1.pos) X.onLog ∧ Disjoint (upSet (wallLines p d).2.pos) X.onLog := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, -⟩ := h
  refine ⟨h3 ▸ frontier_comp hX h1, h4 ▸ frontier_comp hX h2, ?_, ?_⟩
  · obtain ⟨w, -, e⟩ := h1
    have : (wallLines p d).1.below ⊆ X.onLogᶜ := e ▸ connectedComponentIn_subset _ _
    exact disjoint_left.2 fun z hz => this hz
  · obtain ⟨w, -, e⟩ := h2
    have : (wallLines p d).2.above ⊆ X.onLogᶜ := e ▸ connectedComponentIn_subset _ _
    exact disjoint_left.2 fun z hz => this hz

/-- A proper line does not contain another sheet of itself. -/
theorem no_shift (hf : ProperLine f) {i : ℤ} (hi : i ≠ 0) (h : range (deck i ∘ f) ⊆ range f) : False := by
  have h1 : ∀ k : ℕ, deck (k * i) (f 0) ∈ range f := fun k => by
    induction k with
    | zero => exact ⟨0, by simp [deck]⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      have h2 := h ⟨t, rfl⟩
      rw [comp_apply, ht] at h2
      convert h2 using 1
      simp only [deck]; push_cast; ring
  -- the times are bounded
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot (f 0).re)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hf.hi.eventually_gt_atTop (f 0).re)
  have hK : IsCompact (f '' Icc a b) := isCompact_Icc.image hf.cont
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt ((R + ‖f 0‖) / fullTurn)
  obtain ⟨t, ht⟩ := h1 k
  have hre : (f t).re = (f 0).re := by rw [ht, deck_reE]
  have htI : t ∈ Icc a b := by
    constructor
    · by_contra hn; have := ha t (not_le.1 hn).le; simp only [comp_apply] at this; linarith
    · by_contra hn; have := hb t (not_le.1 hn).le; simp only [comp_apply] at this; linarith
  have h2 := hR _ (mem_image_of_mem f htI)
  rw [ht] at h2
  have hπ : 0 < fullTurn := by unfold fullTurn; positivity
  have h3 : ‖(fullTurn * ((k * i : ℤ) : ℂ) * Complex.I : ℂ)‖ = fullTurn * (k * |(i:ℝ)|) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hπ.le]
    congr 1
    rw [Complex.norm_intCast]; push_cast; rw [abs_mul, Nat.abs_cast]
  have h4 : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h5 : fullTurn * (k * |(i:ℝ)|) ≤ R + ‖f 0‖ := by
    rw [← h3]
    calc ‖(fullTurn * ((k * i : ℤ) : ℂ) * Complex.I : ℂ)‖ = ‖deck (k * i) (f 0) - f 0‖ := by
          simp only [deck]; congr 1; push_cast; ring
      _ ≤ ‖deck (k * i) (f 0)‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [div_lt_iff₀ hπ] at hk
  have h6 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg (mul_nonneg h6 hπ.le) (sub_nonneg.2 h4)]

/-- A point is below a line, on it, or above it. -/
theorem tri (hf : ProperLine f) (z : ℂ) : z ∈ downSet f ∨ z ∈ range f ∨ z ∈ upSet f := by
  by_cases h : z ∈ range f
  · exact .inr (.inl h)
  · rcases (hf.sides'.2.2.2.1 ▸ h : z ∈ upSet f ∪ downSet f) with h | h
    · exact .inr (.inr h)
    · exact .inl h

/-- **The sheet is unique.** -/
theorem sheet_uniq {a c T : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c) (h1 : Below a c) (h2 : Below c (deck 1 ∘ a)) {n n' : ℤ}
    (dA : Disjoint (downSet a) (range (deck n ∘ T))) (dC : Disjoint (upSet c) (range (deck n ∘ T)))
    (onA' : range a ⊆ range (deck n' ∘ T)) (onC' : range c ⊆ range (deck n' ∘ T)) : n' = n := by
  by_contra hne
  have key : ∀ {g : ℝ → ℂ}, range g ⊆ range (deck n' ∘ T) → ∀ t, deck (n - n') (g t) ∈ range (deck n ∘ T) := by
    intro g hg t
    obtain ⟨s, hs⟩ := hg ⟨t, rfl⟩
    refine ⟨s, ?_⟩
    rw [← hs]; simp only [comp_apply, deck]; push_cast; ring
  have haa : Below a (deck 1 ∘ a) := h1.trans h2
  have hcc : Below c (deck 1 ∘ c) := h2.trans (N40_4Fin.below_shift ha hc h1 1)
  rcases lt_or_gt_of_ne (sub_ne_zero.2 (Ne.symm hne)) with hi | hi
  · have hB : Below (deck (n - n') ∘ a) a := by
      have := below_deck ha haa hi.le
      rwa [N29_5Fin.deck_zero_comp] at this
    refine no_shift ha hi.ne ?_
    rintro _ ⟨t, rfl⟩
    rcases tri ha ((deck (n - n') ∘ a) t) with h | h | h
    · exact absurd (key onA' t) (disjoint_left.1 dA h)
    · exact h
    · exact absurd h (hB.down (properLine_deck ha _) t)
  · have hB : Below c (deck (n - n') ∘ c) := by
      have := below_deck hc hcc hi.le
      rwa [N29_5Fin.deck_zero_comp] at this
    refine no_shift hc hi.ne' ?_
    rintro _ ⟨t, rfl⟩
    rcases tri hc ((deck (n - n') ∘ c) t) with h | h | h
    · exact absurd h (hB.up (properLine_deck hc _) t)
    · exact h
    · exact absurd (key onC' t) (disjoint_left.1 dC h)

/-- Countably many conditions for a curve to be on a closed curve. -/
def Nr (g T : ℝ → ℂ) : Prop := ∀ q : ℚ, ∀ m : ℕ, ∃ s : ℚ, ‖g q - T s‖ < 1 / ((m : ℝ) + 1)

theorem near_iff {g T : ℝ → ℂ} (hg : Continuous g) (hT : Continuous T) (hc : IsClosed (range T)) : Nr g T ↔ range g ⊆ range T := by
  constructor
  · intro h
    have h1 : range (fun q : ℚ => g q) ⊆ range T := by
      rintro _ ⟨q, rfl⟩
      rw [← hc.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨s, hs⟩ := h q m
      exact ⟨_, ⟨s, rfl⟩, by rw [dist_eq_norm]; exact hs.trans hm⟩
    have h2 : range g ⊆ closure (range fun q : ℚ => g q) := by
      have := (Rat.denseRange_cast (𝕜 := ℝ)).closure_range
      calc range g = g '' closure (range ((↑) : ℚ → ℝ)) := by rw [this, image_univ]
        _ ⊆ closure (g '' range ((↑) : ℚ → ℝ)) := image_closure_subset_closure_image hg
        _ = _ := by rw [← range_comp]; rfl
    exact h2.trans (closure_minimal h1 hc)
  · intro h q m
    obtain ⟨s, hs⟩ := h ⟨(q : ℝ), rfl⟩
    have hpos : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (isOpen_lt ((continuous_const.sub hT).norm) continuous_const)
      ⟨s, show ‖g q - T s‖ < 1 / ((m : ℝ) + 1) by rw [hs, sub_self, norm_zero]; exact hpos⟩
    exact ⟨r, hr⟩

end IGBlueprint.Lib.N48_4Fin
