import IGBlueprint.Lib.N10_7FinLow
import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Lib.N7_3FinLast
import IGBlueprint.Lib.N9_3FinWalks

/-!
# Node 10.7: the two banks beside the way out

`exists_sides`: if the chart `Φ` launches at an interior point `z₀` and the straight ray from `z₀` to
the pole lies in its range, then the closed half-plane off the preimage of that ray splits into two
relatively open parts, one for each side of the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin

/-- The straight way from `z₀` to the pole. -/
def way (z₀ : ℂ) (t : ℝ) : Sph := exchange (pt (-((1 - t : ℝ) : ℂ) / z₀))

theorem continuous_way (z₀ : ℂ) : Continuous (way z₀) := by
  unfold way
  refine N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp ?_)
  exact Continuous.div_const (by fun_prop) _

theorem way_one (z₀ : ℂ) : way z₀ 1 = pole := by
  simp [way, N6_3.exchange_zero]

theorem way_lt {z₀ : ℂ} (h0 : z₀ ≠ 0) {t : ℝ} (ht : t < 1) :
    way z₀ t = pt (((1 - t)⁻¹ : ℝ) * z₀) := by
  have h1 : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - t : ℝ) ≠ 0)
  unfold way
  rw [N6_3.exchange_pt (div_ne_zero (neg_ne_zero.2 h1) h0)]
  congr 1
  push_cast at h1 ⊢
  field_simp

theorem way_inj {z₀ : ℂ} (h0 : z₀ ≠ 0) : Function.Injective (way z₀) := by
  intro a b h
  have h1 := OnePoint.coe_injective (N7_1C.exchange_injective h)
  have h2 : ((1 - a : ℝ) : ℂ) = ((1 - b : ℝ) : ℂ) := by
    have := (div_left_inj' h0).1 h1
    exact neg_injective this
  have h3 : (1 - a : ℝ) = 1 - b := by exact_mod_cast h2
  linarith

/-- **The two sides of the way out.** -/
theorem exists_side {Φ : SphereMap} (hΦ : Zp Φ) (hinf : ∀ p ∈ closure half, Φ p = pole → p = pole)
    {z₀ : ℂ} (h0 : ∀ p ∈ closure half, Φ p = pt z₀ → p = pt 0) (hz₀ : z₀ ≠ 0)
    (hray : ∀ t ∈ Ioo (0 : ℝ) 1, way z₀ t ∈ Φ '' half) (s : Side) :
    ∃ V : Set Sph, (∃ O, IsOpen O ∧ V = O ∩ closure half) ∧ pt 0 ∉ V ∧ pole ∉ V ∧
      (∀ p ∈ closure V, p ∈ V ∨ Φ p ∈ way z₀ '' Icc 0 1) ∧
      (∀ p ∈ V, Φ p ∉ way z₀ '' Icc 0 1) ∧
      s.opp.physicalRay ⊆ V ∧ Disjoint s.physicalRay V := by
  obtain ⟨β, hβc, hβs, hβh⟩ := hΦ.lift one_pos (continuous_way z₀).continuousOn hray
  set f : RawCurve := N1_1.rawOf hβc with hf
  have hfe : ∀ u : unitInterval, f u = β u := fun u => rfl
  have hfi : Function.Injective f := by
    intro u v h
    have h1 : way z₀ u = way z₀ v := by
      rw [← (hβs u u.2).2, ← (hβs v v.2).2]
      exact congrArg Φ h
    exact Subtype.ext (way_inj hz₀ h1)
  set A := Curve.ofRaw f with hA
  have hAt : A.trace = β '' Icc 0 1 := by
    rw [hA, N4_1.trace_ofRaw]
    ext p
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have hβ0 : β 0 = pt 0 := h0 _ (hβs 0 ⟨le_rfl, zero_le_one⟩).1 (by
    rw [(hβs 0 ⟨le_rfl, zero_le_one⟩).2, way_lt hz₀ one_pos]; simp)
  have hβ1 : β 1 = pole := hinf _ (hβs 1 ⟨zero_le_one, le_rfl⟩).1 (by
    rw [(hβs 1 ⟨zero_le_one, le_rfl⟩).2, way_one])
  have hAreal : ∀ x : ℝ, realPt x ∈ A.trace → x = 0 := by
    intro x hx
    rw [hAt] at hx
    obtain ⟨t, ht, e⟩ := hx
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [hβ0, ← realPt_zero] at e; exact (realPt_inj e).symm
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [hβ1] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
    · exact absurd (e ▸ hβh t ⟨h1, h2⟩) (realPt_not_half x)
  have hAs : A.Simple := N4_5B.simple_ofRaw hfi
  have hoff : ∀ σ : Side, Disjoint A.trace σ.physicalRay := fun σ => disjoint_left.2 (by
    rintro _ hp ⟨x, hx, rfl⟩
    have := hAreal x hp
    rw [this] at hx
    exact lt_irrefl (0 : ℝ) (by have h : 0 < σ.sign * 0 := hx; rwa [mul_zero] at h))
  have hw : Walk s A := ⟨by rw [hA, N4_3Rep.start_ofRaw]; exact hβ0, by
    rw [hAt]; rintro _ ⟨t, ht, rfl⟩; exact (hβs t ht).1, hoff _⟩
  have hfin : A.finish = pole := by rw [hA, N4_3Rep.finish_ofRaw]; exact hβ1
  have hAσ : ∀ p ∈ closure half, p ∈ A.trace ↔ Φ p ∈ way z₀ '' Icc 0 1 := by
    intro p hp
    rw [hAt]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hβs t ht).2.symm⟩
    · rintro ⟨t, ht, e⟩
      refine ⟨t, ht, ?_⟩
      rcases ht.1.eq_or_lt with rfl | h1
      · rw [hβ0, h0 p hp (by rw [← e, way_lt hz₀ one_pos]; simp)]
      rcases ht.2.eq_or_lt with rfl | h2
      · rw [hβ1, hinf p hp (by rw [← e, way_one])]
      · exact (hΦ.uni p hp _ (hβh t ⟨h1, h2⟩) (e.symm.trans (hβs t ht).2.symm)).symm
  obtain ⟨-, hS⟩ := side1_incident hw hAs hfin
  set r := incident A s.opp.sign with hr
  have hE := hS.emb
  set D := onSphere r.dom with hD
  have hDi : r.chart '' half = D := hS.image
  have hDh : D ⊆ half := by rw [← hDi]; exact hE.up.image_subset
  have hDA : Disjoint D A.trace := disjoint_left.2 (by
    rintro _ ⟨z, hz, rfl⟩ hm
    exact (hS.dom_sub hz).2 hm)
  have hDcl : closure D ⊆ D ∪ s.opp.physicalRay ∪ A.trace := by
    have h1 : IsClosed (r.chart '' closure half) :=
      (isClosed_closure.isCompact.image_of_continuousOn hE.cont).isClosed
    refine (closure_minimal (by rw [← hDi]; exact image_mono subset_closure) h1).trans ?_
    rintro _ ⟨p, hp, rfl⟩
    rcases closed_cases hp with h2 | h2 | ⟨x, h2⟩
    · exact Or.inl (Or.inl (hDi ▸ ⟨p, h2, rfl⟩))
    · rw [h2, hE.inf]
      right
      rw [← hfin]; exact finish_mem A
    · rcases le_or_gt 0 (s.sign * x) with h3 | h3
      · rw [h2]; exact Or.inr (hS.right h3)
      · have h4 : r.chart p ∈ shut s := by
          rw [← hS.shut_image, h2]; exact ⟨_, ⟨x, h3.le, rfl⟩, rfl⟩
        rw [shut_eq] at h4
        rcases h4 with h4 | h4
        · rw [h4, ← hw.start]; exact Or.inr (start_mem A)
        · exact Or.inl (Or.inr h4)
  have hDo : IsOpen D := by
    rw [← hDi]
    exact hE.cht.isOpen_image
  have hball : ∀ x : ℝ, s.sign * x < 0 → ∃ ε : ℝ, 0 < ε ∧
      pt '' ball (x : ℂ) ε ∩ closure half ⊆ D ∪ s.opp.physicalRay := by
    intro x hx
    have hx0 : x ≠ 0 := fun e => by rw [e, mul_zero] at hx; exact lt_irrefl _ hx
    have h1 : realPt x ∉ A.trace := fun h => hx0 (hAreal x h)
    have hAc : IsClosed A.trace := by
      rw [hAt]; exact (isCompact_Icc.image_of_continuousOn hβc).isClosed
    have h2 : pt ⁻¹' A.traceᶜ ∩ ball (x : ℂ) |x| ∈ 𝓝 (x : ℂ) :=
      ((hAc.isOpen_compl.preimage OnePoint.continuous_coe).inter isOpen_ball).mem_nhds
        ⟨h1, mem_ball_self (abs_pos.2 hx0)⟩
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
    refine ⟨ε, hε, ?_⟩
    set S := pt '' (ball (x : ℂ) ε ∩ H) with hSd
    have hSc : IsPreconnected S :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image pt
        OnePoint.continuous_coe.continuousOn
    have hSA : Disjoint S A.trace := disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩ hm
      exact (h3 hz.1).1 hm)
    have hSD : S ⊆ D := by
      refine hSc.subset_of_closure_inter_subset hDo ?_ ?_
      · have h4 : realPt x ∈ closure D := by
          have h5 : realPt x ∈ r.chart '' shut s := by
            rw [hS.shut_image]; exact ⟨x, hx.le, rfl⟩
          obtain ⟨q, hq, hqe⟩ := h5
          rw [← hqe, ← hDi]
          exact hE.cont.image_closure ⟨q, shut_sub s hq, rfl⟩
        obtain ⟨_, ⟨y, hyB, rfl⟩, hyD⟩ := mem_closure_iff.1 h4 (pt '' ball (x : ℂ) ε)
          (OnePoint.isOpenMap_coe _ isOpen_ball) ⟨_, mem_ball_self hε, rfl⟩
        exact ⟨pt y, ⟨y, ⟨hyB, N17_2Chart.mem_half.1 (hDh hyD)⟩, rfl⟩, hyD⟩
      · rintro p ⟨hp, hpS⟩
        rcases hDcl hp with (h4 | ⟨y, -, h4⟩) | h4
        · exact h4
        · obtain ⟨z, hz, rfl⟩ := hpS
          exact absurd (show realPt y ∈ half from h4 ▸ ⟨z, hz.2, rfl⟩) (realPt_not_half y)
        · exact absurd h4 (disjoint_left.1 hSA hpS)
    rintro p ⟨⟨z, hz, rfl⟩, hp⟩
    rcases closed_cases hp with h4 | h4 | ⟨y, h4⟩
    · exact Or.inl (hSD ⟨z, ⟨hz, N17_2Chart.mem_half.1 h4⟩, rfl⟩)
    · exact absurd h4 (OnePoint.coe_ne_infty _)
    · right
      refine ⟨y, ?_, h4.symm⟩
      have h5 := (h3 hz).2
      rw [OnePoint.coe_injective h4, mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] at h5
      show 0 < s.opp.sign * y
      rw [sign_opp]
      have h6 := abs_lt.1 h5
      cases s
      · simp only [Side.sign] at hx ⊢
        have : 0 < x := by linarith
        rw [abs_of_pos this] at h6
        linarith [h6.1]
      · simp only [Side.sign] at hx ⊢
        have : x < 0 := by linarith
        rw [abs_of_neg this] at h6
        linarith [h6.2]
  choose! ε hε hεs using hball
  have hrc : s.opp.physicalRay ⊆ closure half := by
    rintro _ ⟨x, -, rfl⟩; exact realPt_mem x
  refine ⟨D ∪ s.opp.physicalRay, ⟨D ∪ ⋃ x ∈ {x : ℝ | s.sign * x < 0}, pt '' ball (x : ℂ) (ε x),
    hDo.union (isOpen_biUnion fun x _ => OnePoint.isOpenMap_coe _ isOpen_ball), ?_⟩, ?_, ?_, ?_, ?_,
    subset_union_right, ?_⟩
  · ext p
    constructor
    · rintro (h1 | ⟨x, hx, rfl⟩)
      · exact ⟨Or.inl h1, subset_closure (hDh h1)⟩
      · have hx' : s.sign * x < 0 := by
          have : 0 < s.opp.sign * x := hx
          rw [sign_opp] at this; linarith
        exact ⟨Or.inr (mem_biUnion hx' ⟨_, mem_ball_self (hε x hx'), rfl⟩), realPt_mem x⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl h1
      · obtain ⟨x, hx, h3⟩ := mem_iUnion₂.1 h1
        exact hεs x hx ⟨h3, h2⟩
  · rintro (h1 | ⟨x, hx, h1⟩)
    · exact absurd (hDh h1) (realPt_not_half 0 ∘ (by rw [realPt_zero]; exact id))
    · have : x = 0 := realPt_inj (h1.trans realPt_zero.symm)
      rw [this] at hx
      exact lt_irrefl (0 : ℝ) (by have h : 0 < s.opp.sign * 0 := hx; rwa [mul_zero] at h)
  · rintro (h1 | ⟨x, hx, h1⟩)
    · obtain ⟨z, -, e⟩ := hDh h1
      exact OnePoint.coe_ne_infty _ e
    · exact OnePoint.coe_ne_infty _ h1
  · have hcl : closure (D ∪ s.opp.physicalRay) ⊆ D ∪ s.opp.physicalRay ∪ A.trace := by
      rw [closure_union]
      refine union_subset hDcl ?_
      have h1 : s.opp.physicalRay ⊆ closure D := by
        rintro _ ⟨x, hx, rfl⟩
        have h5 : realPt x ∈ r.chart '' shut s := by
          rw [hS.shut_image]
          have : 0 < s.opp.sign * x := hx
          rw [sign_opp] at this
          exact ⟨x, by show s.sign * x ≤ 0; linarith, rfl⟩
        obtain ⟨q, hq, hqe⟩ := h5
        rw [← hqe, ← hDi]
        exact hE.cont.image_closure ⟨q, shut_sub s hq, rfl⟩
      exact (closure_minimal h1 isClosed_closure).trans hDcl
    intro p hp
    have hpc : p ∈ closure half := closure_minimal
      (union_subset (hDh.trans subset_closure) hrc) isClosed_closure hp
    rcases hcl hp with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((hAσ p hpc).1 h1)
  · intro p hp hm
    rcases hp with h1 | h1
    · exact disjoint_left.1 hDA h1 ((hAσ p (subset_closure (hDh h1))).2 hm)
    · exact disjoint_left.1 (hoff s.opp) ((hAσ p (hrc h1)).2 hm) h1
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ (h1 | ⟨y, hy, h1⟩)
    · exact realPt_not_half x (hDh h1)
    · rw [realPt_inj h1] at hy
      have h2 : 0 < s.opp.sign * x := hy
      have h3 : 0 < s.sign * x := hx
      rw [sign_opp] at h2
      linarith

theorem isClosed_way (z₀ : ℂ) : IsClosed (way z₀ '' Icc 0 1) :=
  (isCompact_Icc.image (continuous_way z₀)).isClosed

/-- **The two sides of the way out.** -/
theorem exists_sides {Φ : SphereMap} (hΦ : Zp Φ) (hinf : ∀ p ∈ closure half, Φ p = pole → p = pole)
    {z₀ : ℂ} (h0 : ∀ p ∈ closure half, Φ p = pt z₀ → p = pt 0) (h0' : Φ (pt 0) = pt z₀)
    (hinf' : Φ pole = pole) (hz₀ : z₀ ≠ 0) (hray : ∀ t ∈ Ioo (0 : ℝ) 1, way z₀ t ∈ Φ '' half) :
    ∃ V : Side → Set Sph, (∀ s, (∃ O, IsOpen O ∧ V s = O ∩ closure half) ∧ pt 0 ∉ V s ∧ pole ∉ V s ∧
      (∀ p ∈ closure (V s), p ∈ V s ∨ Φ p ∈ way z₀ '' Icc 0 1) ∧
      Disjoint s.opp.physicalRay (V s)) ∧
      ∀ s, ∀ p ∈ closure half, Φ p ∉ way z₀ '' Icc 0 1 → p ∈ V s ∨ p ∈ V s.opp := by
  obtain ⟨U, ⟨O, hO, hOU⟩, hU0, hUp, hUc, hUn, hUr, hUl⟩ := exists_side hΦ hinf h0 hz₀ hray .left
  set A := {p ∈ closure half | Φ p ∈ way z₀ '' Icc 0 1} with hA
  have hAc : IsClosed A := by
    have := hΦ.cont.preimage_isClosed_of_isClosed isClosed_closure (isClosed_way z₀)
    exact this
  have hUh : U ⊆ closure half := by rw [hOU]; exact inter_subset_right
  have hz : Φ (pt 0) ∈ way z₀ '' Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h0', way_lt hz₀ one_pos]; simp⟩
  have hp : Φ pole ∈ way z₀ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hinf', way_one]⟩
  set U' := closure half \ (closure U ∪ A) with hU'
  have hcl : ∀ p ∈ closure half, p ∈ closure U ∪ A ↔ p ∈ U ∪ A := by
    intro p hpc
    constructor
    · rintro (h | h)
      · rcases hUc p h with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨hpc, h1⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (subset_closure h)
      · exact Or.inr h
  refine ⟨fun s => if s = .left then U' else U, ?_, ?_⟩
  · intro s
    cases s
    · simp only [ite_true, Side.opp]
      refine ⟨⟨(closure U ∪ A)ᶜ, (isClosed_closure.union hAc).isOpen_compl, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [hU', Set.sdiff_eq, inter_comm]
      · exact fun h => h.2 (Or.inr ⟨h.1, hz⟩)
      · exact fun h => h.2 (Or.inr ⟨h.1, hp⟩)
      · intro p hpU
        have hpc : p ∈ closure half := closure_minimal (Set.sdiff_subset) isClosed_closure hpU
        by_cases hpA : Φ p ∈ way z₀ '' Icc 0 1
        · exact Or.inr hpA
        left
        refine ⟨hpc, fun h => ?_⟩
        rcases (hcl p hpc).1 h with h1 | h1
        · rw [hOU] at h1
          obtain ⟨q, hq, hqU⟩ := mem_closure_iff.1 hpU O hO h1.1
          exact hqU.2 (Or.inl (subset_closure (by rw [hOU]; exact ⟨hq, hqU.1⟩)))
        · exact hpA h1.2
      · refine disjoint_left.2 fun p h1 h2 => h2.2 (Or.inl (subset_closure (hUr ?_)))
        exact h1
    · simp only [reduceCtorEq, ite_false, Side.opp]
      exact ⟨⟨O, hO, hOU⟩, hU0, hUp, hUc, hUl⟩
  · intro s p hpc hpA
    have h1 : p ∈ U' ∨ p ∈ U := by
      by_cases h : p ∈ U
      · exact Or.inr h
      · refine Or.inl ⟨hpc, fun h2 => ?_⟩
        rcases (hcl p hpc).1 h2 with h3 | h3
        · exact h h3
        · exact hpA h3.2
    cases s
    · simpa [Side.opp] using h1
    · simpa [Side.opp] using h1.symm

theorem norm_way {z₀ : ℂ} (h0 : z₀ ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : r < ‖z₀‖) :
    way z₀ t ∉ lowC r := by
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [way_one]
    rintro ⟨z, -, e⟩
    exact OnePoint.coe_ne_infty _ e
  · rw [way_lt h0 h1, mem_lowC, norm_mul, Complex.norm_real, not_le, Real.norm_of_nonneg
      (inv_nonneg.2 (by linarith))]
    have : 1 ≤ (1 - t)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith [ht.1])
    nlinarith [norm_nonneg z₀]

/-- **The two regions as regions of a test.** -/
theorem exists_regs {Φ : SphereMap} (hΦ : Zp Φ) (hinf : ∀ p ∈ closure half, Φ p = pole → p = pole)
    {z₀ : ℂ} (h0 : ∀ p ∈ closure half, Φ p = pt z₀ → p = pt 0) (h0' : Φ (pt 0) = pt z₀)
    (hinf' : Φ pole = pole) (hz₀ : z₀ ≠ 0) (hray : ∀ t ∈ Ioo (0 : ℝ) 1, way z₀ t ∈ Φ '' half)
    {r : ℝ} (hr : r < ‖z₀‖) :
    ∃ V : Side → Set Sph, (∀ s, Reg Φ s.opp (V s) r ∧ Disjoint s.opp.physicalRay (V s)) ∧
      ∀ s, ∀ p ∈ closure half, Φ p ∈ lowC r → p ∈ V s ∨ p ∈ V s.opp := by
  obtain ⟨V, hV, hc⟩ := exists_sides hΦ hinf h0 h0' hinf' hz₀ hray
  have hw : ∀ q, q ∈ way z₀ '' Icc 0 1 → q ∉ lowC r := by
    rintro _ ⟨t, ht, rfl⟩; exact norm_way hz₀ ht hr
  refine ⟨V, fun s => ⟨⟨(hV s).1, (hV s).2.1, (hV s).2.2.1, fun p _ hpc hp => ?_⟩, (hV s).2.2.2.2⟩,
    fun s p hp hl => hc s p hp fun h => hw _ h hl⟩
  rcases hp with hp | hp
  · rcases (hV s).2.2.2.1 p hpc with h | h
    · exact absurd h hp
    · exact hw _ h
  · rcases (hV s).2.2.2.1 p hpc with h | h
    · exact absurd h (disjoint_left.1 (hV s).2.2.2.2 hp)
    · exact hw _ h

end IGBlueprint.Lib.N10_7Fin
