import IGBlueprint.Lib.N5_4FinLand
import IGBlueprint.Lib.N5_4Restart
import IGBlueprint.Lib.N5_2FinM
import IGBlueprint.Lib.N15_3Return
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.S02Path

/-!
# Node 5.4: the direct clause

* `ae_noReturn`: almost surely the curve is not at `0` after time `0`.
* `ae_gap`: almost surely the curve does not visit the intervals between `0` and the first marks.
* `confined_of_land`: a curve with these properties that lands in a tube off the real line except
  near the ends is a confined landing with the direct clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint

local notation "I" => unitInterval

theorem ae_noReturn {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ c ∂chordal k w, N15_3R.NoReturn c := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨e, X, hR, hX, hlaw₀⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  obtain ⟨F, B, hE⟩ := hR.2.1
  have h8 := n2_8 k w hk' hw
  rw [← hlaw] at h8
  rw [N6_3.chordal_eq_raw hk.1 hw.1 hR]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
    N15_3R.measurableSet_noReturn).2 ?_
  filter_upwards [ae_of_ae_map hX h8, N9_2Flow.ae_driver hR, N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hR,
    hE.2.2.2.2.2] with ω hs hg hinj hp
  have hl : 0 < (X ω).life := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hz, -⟩ := hp
    exact hw.2 (hz h0)
  have hη0 : (X ω).η 0 = 0 := hg.1.1.1
  show N15_3R.NoReturn (Curve.ofRaw (PathMeasurable.raw (X ω)))
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg.1)]
  obtain ⟨φ, -, hsurj, hφ0, hφ1, hrun, hlife⟩ := N5_2Fin.path_clock hg.1 hs hl
  intro τ hτ hτ0 hτe
  obtain ⟨u, hu⟩ := hsurj ⟨τ, hτ⟩
  have hu' : (φ u : ℝ) = τ := congrArg Subtype.val hu
  have h1 := hrun u
  rw [hu', hτe] at h1
  rcases hτ.2.lt_or_eq with hlt | heq
  · obtain ⟨h2, h3⟩ := hlife u (by rw [hu']; exact hlt)
    rw [Stage.fromTime, ite_eq_left h2] at h1
    have h4 : (X ω).η 0 = (X ω).η ((u : ℝ) / (1 - u)).toNNReal := by
      rw [hη0]; exact OnePoint.coe_injective h1
    have h5 := hinj (by simp) (show _ ≤ _ from h3.le) h4
    have h6 : (u : ℝ) / (1 - u) ≤ 0 := Real.toNNReal_eq_zero.1 h5.symm
    have h7 : (u : ℝ) = 0 := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - u)).1 h6
      exact le_antisymm (by linarith) u.2.1
    have h8 : u = 0 := Subtype.ext h7
    rw [h8, hφ0] at hu'
    exact hτ0.ne hu'
  · have h2 := hrun 1
    rw [hφ1] at h2
    have h3 : (X ω).path.run ((1 : I) : ℝ) = pt 0 := by rw [← hτe, heq]; rfl
    rw [h3] at h2
    have h4 : (X ω).fromTime ((1 : I) : ℝ) = (X ω).endPoint := by simp [Stage.fromTime]
    rw [h4, Stage.endPoint] at h2
    by_cases htop : (X ω).life = ⊤
    · rw [ite_eq_left htop] at h2
      exact OnePoint.infty_ne_coe _ h2.symm
    · rw [ite_eq_right htop] at h2
      have h5 : (X ω).η 0 = (X ω).η (X ω).life.toNNReal := by
        rw [hη0]; exact OnePoint.coe_injective h2
      have h6 := hinj (by simp) (show _ ≤ _ from (ENNReal.coe_toNNReal htop).le) h5
      exact (ENNReal.toNNReal_pos hl.ne' htop).ne h6

/-- **The gaps next to `0` are not visited.** -/
theorem ae_gap {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmk : ∀ d, ∀ p ∈ w.atSide d, c₀ ≤ |p.1|) :
    ∀ᵐ c ∂chordal k w, ∀ x : ℝ, x ≠ 0 → |x| < c₀ → realPt x ∉ c.trace := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have hcum : ∀ (d : Side) (x : ℝ), |x| < c₀ → w.cum d |x| = 0 := by
    intro d x hx
    rw [N14_1.cum_list', List.map_congr_left (g := fun _ => (0 : ℝ)) fun p hp =>
      ite_eq_right (not_le.2 (hx.trans_le (hmk d p hp)))]
    simp
  have h1 := N5_1Full.n5_1_full k w .right (Ioo 0 c₀) 0 hk' hw
    ⟨isOpen_Ioo, isConnected_Ioo hc₀, fun x hx => by simpa [Side.ray, Side.sign] using hx.1,
      fun x hx => hcum _ x (by rw [abs_of_pos hx.1]; exact hx.2)⟩ hav
  have h2 := N5_1Full.n5_1_full k w .left (Ioo (-c₀) 0) 0 hk' hw
    ⟨isOpen_Ioo, isConnected_Ioo (by linarith),
      fun x hx => by simpa [Side.ray, Side.sign] using hx.2,
      fun x hx => hcum _ x (by rw [abs_of_neg hx.2]; linarith [hx.1])⟩ hav
  filter_upwards [h1, h2] with c a1 a2 x hx0 hx hxc
  have hx' := abs_lt.1 hx
  rcases lt_or_gt_of_ne hx0 with h | h
  · exact Set.disjoint_left.1 a2 hxc ⟨hx'.1, h⟩
  · exact Set.disjoint_left.1 a1 hxc ⟨h, hx'.2⟩

theorem im_nonneg_of_mem {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  by_contra hlt
  have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
    OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := mem_closure_iff.1 h _ ho ⟨z, not_le.1 hlt, rfl⟩
  have e : b = a := OnePoint.coe_injective hab
  have h1 : 0 < b.im := hb
  have h2 : a.im < 0 := ha
  rw [e] at h1
  linarith

/-- **From a landing to a direct confined landing.** -/
theorem confined_of_land {c : Curve} {x₀ b₁ c₀ : ℝ} {K : Set ℂ} {J : Set ℝ} {T U : Region}
    {d : Prop} (h0 : c.run 0 = pt 0) (htr : c.trace ⊆ closure half) (hnr : N15_3R.NoReturn c)
    (hgap : ∀ x : ℝ, x ≠ 0 → |x| < c₀ → realPt x ∉ c.trace) (hb : b₁ < x₀)
    (hIJ : Icc (x₀ - b₁) (x₀ + b₁) ⊆ J) (hKT : ∀ z ∈ K, pt z ∈ T)
    (hKE : ∀ z ∈ K, z.im = 0 → |z.re| < c₀ ∨ |z.re - x₀| < b₁)
    (hc : c ∈ Land (Icc (x₀ - b₁) (x₀ + b₁)) K) : ConfinedLanding c J T U d := by
  obtain ⟨t₁, h1, h2⟩ := mem_land_run.1 hc
  set A : Set Sph := realPt '' Icc (x₀ - b₁) (x₀ + b₁) with hA
  have hAc : IsClosed A := (isCompact_Icc.image N15_1.continuous_realPt).isClosed
  have hcr := N17_2Window.continuous_run c
  have hZ : IsCompact (Icc (0 : ℝ) t₁ ∩ c.run ⁻¹' A) :=
    isCompact_Icc.inter_right (hAc.preimage hcr)
  obtain ⟨t, ⟨ht, htA⟩, hmin⟩ := hZ.exists_isLeast ⟨t₁, ⟨t₁.2.1, le_rfl⟩, h1⟩
  have ht1 : t ≤ 1 := ht.2.trans t₁.2.2
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h => ?_
    have h3 : c.run t ∈ A := htA
    rw [← h, h0] at h3
    obtain ⟨x, hx, hxe⟩ := h3
    have : ((x : ℝ) : ℂ) = 0 := OnePoint.coe_injective hxe
    have hx0 : x = 0 := by exact_mod_cast this
    linarith [hx.1]
  have hK : ∀ s ∈ Icc (0 : ℝ) t, ∃ z ∈ K, pt z = c.run s := fun s hs =>
    h2 ⟨s, hs.1, hs.2.trans ht1⟩ (hs.2.trans ht.2)
  have hH : ∀ s ∈ Ioo (0 : ℝ) t, c.run s ∈ half := by
    intro s hs
    obtain ⟨z, hz, hzs⟩ := hK s ⟨hs.1.le, hs.2.le⟩
    have hsI : s ∈ I := ⟨hs.1.le, hs.2.le.trans ht1⟩
    have hst : c.run s ∈ c.trace := ⟨s, hsI, rfl⟩
    have him : 0 ≤ z.im := by
      have := htr hst
      rw [← hzs] at this
      exact im_nonneg_of_mem this
    rcases him.lt_or_eq with hlt | heq
    · rw [← hzs]; exact ⟨z, hlt, rfl⟩
    · exfalso
      have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using heq.symm)
      rcases hKE z hz heq.symm with h3 | h3
      · rcases eq_or_ne z.re 0 with h4 | h4
        · refine hnr s hsI hs.1 ?_
          rw [← hzs, hzr, h4]; simp
        · refine hgap _ h4 h3 ?_
          show pt ((z.re : ℝ) : ℂ) ∈ c.trace
          rw [← hzr, hzs]; exact hst
      · have h4 := abs_lt.1 h3
        have : t ≤ s := hmin ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, by
          show c.run s ∈ A
          rw [← hzs]
          exact ⟨z.re, ⟨by linarith, by linarith⟩, by rw [realPt, ← hzr]⟩⟩
        linarith [hs.2]
  refine ⟨t, ⟨ht0, ht1⟩, image_mono hIJ htA, ?_, fun s hs hn => absurd (hH s hs) hn, fun _ => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, hzs⟩ := hK s hs
    exact hzs ▸ hKT z hz
  · rintro _ ⟨s, hs, rfl⟩
    exact hH s hs

/-! ### Dropping the marks at `0` -/

/-- The word without its marks at `0`. -/
def nz (w : Word) : Word := ⟨w.left.filter fun p => p.1 ≠ 0, w.right.filter fun p => p.1 ≠ 0⟩

theorem mem_nz {w : Word} {d : Side} {p : ℝ × ℝ} : p ∈ (nz w).atSide d ↔
    p ∈ w.atSide d ∧ p.1 ≠ 0 := by
  cases d <;> simp [nz, Word.atSide, Side.select]

theorem ready_nz {w : Word} (hw : w.ordered) : (nz w).ready := by
  obtain ⟨⟨a, b⟩, c, d⟩ := (N7_1K.ordered_iff w).1 hw
  refine (N4_6.ready_of_away ((N7_1K.ordered_iff _).2 ⟨⟨a.filter _, fun p hp => ?_⟩, c.filter _,
    fun p hp => ?_⟩) fun s p hp => (mem_nz.1 hp).2).1
  · exact b p (List.mem_filter.1 hp).1
  · exact d p (List.mem_filter.1 hp).1

theorem sum_nz {l : Marks} {x : ℝ} (hx : 0 ≤ x) :
    (l.map fun p => if |p.1| ≤ x then p.2 else 0).sum =
      ((l.filter fun p => p.1 ≠ 0).map fun p => if |p.1| ≤ x then p.2 else 0).sum +
        (l.map fun p => if |p.1| ≤ 0 then p.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hp : p.1 = 0
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, abs_zero, hx, ite_true, ih,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, le_refl]
      ring
    · have h0 : ¬ |p.1| ≤ 0 := not_le.2 (abs_pos.2 hp)
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_false_eq_true,
        decide_true, ite_true, h0, ite_false, ih]
      ring

theorem cum_nz {w : Word} {d : Side} (h0 : w.cum d 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    (nz w).cum d x = w.cum d x := by
  rw [N14_1.cum_list'] at h0
  rw [N14_1.cum_list', N14_1.cum_list', sum_nz (l := w.atSide d) hx, h0, add_zero]
  cases d <;> rfl

theorem exists_lower (l : Marks) (h : ∀ p ∈ l, p.1 ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p ∈ l, c₀ ≤ |p.1| := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons p l ih =>
    obtain ⟨c, hc, h1⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨min c |p.1|, lt_min hc (abs_pos.2 (h p List.mem_cons_self)), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h1 q hq)

end IGBlueprint.Lib.N5_4Fin
