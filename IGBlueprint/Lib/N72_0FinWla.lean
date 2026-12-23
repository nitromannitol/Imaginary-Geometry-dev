import IGBlueprint.Lib.N72_0FinArc
import IGBlueprint.Lib.N72_3FinRooPth
import IGBlueprint.Lib.N72_0FinEch
import IGBlueprint.Lib.N57_2FinCev
import IGBlueprint.Lib.N72_3FinLapSph
import IGBlueprint.Lib.N72_3FinLapLin

/-!
# Node 72.0: the banks of the rest of a path between two walls: the region

`y` is the later path in the half-plane, `E` the chart of the domain of the past in the logarithmic plane. `out_fill`: what `E` takes outside the band is
outside the filled path. `in_fill`: near the target, what `E` takes into the band is in the filled path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Wls

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N57_2Fin (wp wp_cont wp_inj wp_ne wp_wc south_out)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N72_3Fin.Roo (Hc H_sub closed_Hc)

/-- **A lifted ray between two walls**: what is used of it. -/
structure Sl (a c : Passage) (d : InwardLift) : Prop where
  str : N48_4Fin.Str a c
  band : ∀ t, d.L t ∈ Bd a c
  wall : ∀ u ∈ Wl a c, ∃ t, d.L t = u
  bka : ∀ x y, x < y → ∀ t, d.L t = a.pos x → ∃ s < t, d.L s = a.pos y
  bkc : ∀ x y, x < y → ∀ t, d.L t = c.pos x → ∃ s < t, d.L s = c.pos y
  cap : ∀ M, ∃ R, ∀ u ∈ Bd a c, u.re < R → (∃ t, d.L t = u) ∨
    ∀ G : Set ℂ, IsPreconnected G → u ∈ G → Disjoint G (Wl a c) → ∀ z ∈ G, z.re < M

/-- The point of the cover over a point of the half-plane in turns. -/
def gp (z : ℂ) : Sph := wp (fullTurn * z)

/-- The coordinate in turns. -/
def gc (x : Sph) : ℂ := wc x / fullTurn

theorem ft_pos : 0 < fullTurn := by unfold fullTurn; positivity
theorem ft_ne : (fullTurn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ft_pos.ne'
theorem gp_cont : Continuous gp := wp_cont.comp (by fun_prop)
theorem gp_inj : Function.Injective gp := fun _ _ h => mul_left_cancel₀ ft_ne (wp_inj h)
theorem gp_ne (z : ℂ) : gp z ≠ pt 0 := wp_ne _
theorem gp_gc {x : Sph} (h : x ≠ pt 0) : gp (gc x) = x := by unfold gp gc; rw [mul_div_cancel₀ _ ft_ne]; exact wp_wc h
theorem gc_gp (z : ℂ) : gc (gp z) = z := gp_inj (gp_gc (gp_ne z))

theorem gp_open : IsOpenMap gp := by
  have h1 : IsOpenMap (fun z : ℂ => (fullTurn : ℂ) * z) := (Homeomorph.mulLeft₀ _ ft_ne).isOpenMap
  have h2 : IsOpenMap (fun z : ℂ => exchange (pt z)) := by
    have h3 : IsOpenMap exchange := by
      intro O hO
      have : exchange '' O = exchange ⁻¹' O := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; rwa [mem_preimage, N3_2.exchange_exchange]
        · exact fun h => ⟨_, h, N3_2.exchange_exchange x⟩
      rw [this]; exact hO.preimage N17_2Rev.continuous_exchange
    exact h3.comp OnePoint.isOpenEmbedding_coe.isOpenMap
  exact h2.comp h1

theorem gc_cont : ContinuousOn gc {pt 0}ᶜ := fun x hx => by
  have h : ContinuousAt gc x := by
    rw [ContinuousAt, tendsto_def]
    intro s hs
    obtain ⟨O, hO, ho, hx'⟩ := _root_.mem_nhds_iff.1 hs
    refine mem_of_superset ((gp_open O ho).mem_nhds ⟨_, hx', gp_gc hx⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hO (by rwa [gc_gp])
  exact h.continuousWithinAt

theorem gp_half {z : ℂ} : gp z ∈ half ↔ z ∈ H := by
  refine N57_2Fin.exch_half.trans ⟨?_, fun h => ⟨_, ?_, rfl⟩⟩
  · rintro ⟨w, hw, e⟩
    have e' : w = fullTurn * z := OnePoint.coe_injective e
    have h1 : 0 < w.im := hw
    rw [e', Complex.im_ofReal_mul] at h1
    exact (mul_pos_iff_of_pos_left ft_pos).1 h1
  · show 0 < (_ : ℂ).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ft_pos h

/-- The south pole. -/
theorem south : ∃ s : ℝ, 0 < s ∧ gp (-(s : ℂ) * Complex.I) = north (-1) := by
  refine ⟨fullTurn⁻¹, inv_pos.2 ft_pos, ?_⟩
  have h : (fullTurn : ℂ) * (-((fullTurn⁻¹ : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    push_cast; rw [← mul_assoc, mul_neg, mul_inv_cancel₀ ft_ne]; ring
  show exchange (pt _) = _
  rw [h, N43_3Fin.exch_pt (neg_ne_zero.2 Complex.I_ne_zero)]
  unfold north; congr 1; push_cast; simp

/-- The path in the half-plane and its curve in the cover. -/
structure Crv (X : Curve) (y : ℝ≥0 → ℂ) (κ : ℝ≥0 → ℝ) : Prop where
  mono : StrictMono κ
  mem : ∀ t, κ t ∈ Ico (0:ℝ) 1
  surj : ∀ x ∈ Ico (0:ℝ) 1, ∃ t, κ t = x
  run : ∀ t, X.run (κ t) = gp (y t)
  fin : X.run 1 = pt 0

theorem Crv.trace {X : Curve} {y : ℝ≥0 → ℂ} {κ : ℝ≥0 → ℝ} (h : Crv X y κ) : X.trace = gp '' range y ∪ {pt 0} := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    rcases hu.2.lt_or_eq with h1 | h1
    · obtain ⟨t, rfl⟩ := h.surj u ⟨hu.1, h1⟩
      exact Or.inl ⟨_, ⟨t, rfl⟩, (h.run t).symm⟩
    · exact Or.inr (by rw [h1]; exact h.fin)
  · rintro (⟨_, ⟨t, rfl⟩, rfl⟩ | rfl)
    · exact ⟨κ t, ⟨(h.mem t).1, (h.mem t).2.le⟩, h.run t⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h.fin⟩

/-- **What is connected to the axis off the path is outside the filled path.** -/
theorem off_fill {X : Curve} {y : ℝ≥0 → ℂ} {κ : ℝ≥0 → ℝ} (h : Crv X y κ) (hy : ∀ t, y t ∈ Hc) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A (range y))
    {v : ℂ} (hv : v ∈ A) (hv0 : v.im ≤ 0) {z : ℂ} (hz : z ∈ A) : gp z ∉ coverFill X.trace := by
  obtain ⟨s₀, hs, e⟩ := south
  unfold coverFill
  rw [mem_compl_iff, not_not]
  let R : Set ℂ := {w | w.im < 0}
  have hR : Convex ℝ R := convex_halfSpace_im_lt 0
  have hsR : -(s₀ : ℂ) * Complex.I ∈ R := by show (_ : ℂ).im < 0; simpa using hs
  have hvR : v ∈ closure R := by
    have : closure R = {w : ℂ | w.im ≤ 0} := Complex.closure_setOfPred_im_lt 0
    rw [this]; exact hv0
  have h1 : IsPreconnected (insert v R) := hR.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hvR subset_closure)
  have h2 : IsPreconnected (A ∪ insert v R) := hA.union v hv (mem_insert _ _) h1
  have h3 : gp '' (A ∪ insert v R) ⊆ X.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hT
    rw [h.trace] at hT
    rcases hT with ⟨w', hw', e'⟩ | h0
    · obtain rfl := gp_inj e'
      rcases hw with hw | rfl | hw
      · exact Set.disjoint_left.1 hd hw hw'
      · exact Set.disjoint_left.1 hd hv hw'
      · obtain ⟨t, rfl⟩ := hw'
        exact absurd (hy t) (not_le.2 (show (y t).im < 0 from hw))
    · exact gp_ne _ h0
  have h4 := (h2.image gp gp_cont.continuousOn).subset_connectedComponentIn (x := north (-1)) ⟨_, Or.inr (Or.inr hsR), e⟩ h3
  exact h4 ⟨z, Or.inl hz, rfl⟩

section
variable {a c : Passage} {d : InwardLift} {τ : ℝ} {E : ℂ → ℂ} {y : ℝ≥0 → ℂ} {P : Set ℂ} {X : Curve} {κ : ℝ≥0 → ℝ}

theorem ex_open (hE : Ey d τ E y P) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ H) : IsOpen (E '' O) :=
  SmallGammaGeodesics.CC.isOpen_image_conf hO (hE.hol.mono hs) fun z hz w hw e => hE.inj z (hs hz) w (hE.sub (hs hw)) e

/-- The preimage of a bounded set is bounded up to turns, so the preimage of a compact set is compact. -/
theorem ex_proper (hE : Ey d τ E y P) (hlow : ∀ M, ∃ R, ∀ z ∈ Hc, R < z.im → (E z).re < M) {C : Set ℂ} (hC : IsCompact C) : IsCompact {z | z ∈ Hc \ P ∧ E z ∈ C} := by
  have hcl : ∀ {S : Set ℂ} {M : ℝ}, IsClosed S → (∀ u ∈ S, u.re ≤ M) → IsClosed {z | z ∈ Hc \ P ∧ E z ∈ S} := by
    intro S M hS hM
    refine isClosed_of_closure_subset fun z hz => ?_
    have hzH : z ∈ Hc := closure_minimal (fun w hw => hw.1.1) closed_Hc hz
    have hzP : z ∉ P := fun hzP => by
      have h1 : (𝓝[{z | z ∈ Hc \ P ∧ E z ∈ S}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
      have h2 := ((hE.pol z hzP).mono_left (nhdsWithin_mono z fun w (hw : w ∈ {z | z ∈ Hc \ P ∧ E z ∈ S}) => hw.1)).eventually (eventually_gt_atTop M)
      obtain ⟨w, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
      linarith [hM _ h4.2]
    refine ⟨⟨hzH, hzP⟩, ?_⟩
    have h1 := ((hE.cE z ⟨hzH, hzP⟩).mono fun w (hw : w ∈ {z | z ∈ Hc \ P ∧ E z ∈ S}) => hw.1).mem_closure_image hz
    exact closure_minimal (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) hS h1
  obtain ⟨M, hM⟩ := hC.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := hlow (-M)
  have hK : IsCompact {z : ℂ | z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (0:ℝ) B} := by
    have : {z : ℂ | z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (0:ℝ) B} = Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) B := rfl
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  have hK' := hK.inter_right (hcl (S := {u : ℂ | u.re ≤ M}) (isClosed_le Complex.continuous_re continuous_const) fun u hu => hu)
  obtain ⟨M', hM'⟩ := (hK'.image_of_continuousOn (hE.cE.mono fun z hz => hz.2.1)).isBounded.exists_norm_le
  have hreM : ∀ u ∈ C, u.re ≤ M := fun u hu => (Complex.re_le_norm u).trans (hM u hu)
  refine Metric.isCompact_of_isClosed_isBounded (hcl hC.isClosed hreM) ?_
  have hp := ft_pos
  refine (isBounded_iff_forall_norm_le.2 ⟨(M + M') / fullTurn + 1 + B, ?_⟩)
  rintro z ⟨hz, hzC⟩
  have h1 : z.im ≤ B := not_lt.1 fun h => by
    have := hB z hz.1 h
    have h2 := (Complex.abs_re_le_norm (E z)).trans (hM _ hzC)
    linarith [neg_le_of_abs_le h2]
  have h2 : ‖E (z + (-⌊z.re⌋ : ℤ))‖ ≤ M' := hM' _ ⟨_, ⟨⟨⟨by simp [Int.floor_le], by simpa [add_comm] using (Int.lt_floor_add_one z.re).le⟩, by
    rw [N72_3Fin.Roo.add_int_im]; exact ⟨hz.1, h1⟩⟩, ⟨by show 0 ≤ (_ : ℂ).im; rw [N72_3Fin.Roo.add_int_im]; exact hz.1, fun h => hz.2 ((hE.perP _ _).1 h)⟩, by
    show (E _).re ≤ M
    rw [hE.per]; simpa [deck] using hreM _ hzC⟩, rfl⟩
  rw [hE.per] at h2
  have h3 : ‖((-⌊z.re⌋ : ℤ) : ℝ) * fullTurn‖ ≤ M + M' := by
    have e : (deck (-⌊z.re⌋) (E z)).im - (E z).im = ((-⌊z.re⌋ : ℤ) : ℝ) * fullTurn := by simp [deck, mul_comm]
    rw [← e]
    calc _ ≤ |(deck (-⌊z.re⌋) (E z)).im| + |(E z).im| := abs_sub _ _
      _ ≤ _ := by linarith [(Complex.abs_im_le_norm (deck (-⌊z.re⌋) (E z))).trans h2, (Complex.abs_im_le_norm (E z)).trans (hM _ hzC)]
  have h4 : |((⌊z.re⌋ : ℤ) : ℝ)| ≤ (M + M') / fullTurn := by
    rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul]
    rw [Real.norm_eq_abs] at h3
    push_cast at h3; rwa [neg_mul, abs_neg] at h3
  have h5 : |z.re| ≤ (M + M') / fullTurn + 1 := by
    have h6 := abs_le.1 h4
    rw [abs_le]; constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re, h6.1, h6.2]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ _ := by rw [abs_of_nonneg (show 0 ≤ z.im from hz.1)]; linarith

/-- **Outside the band is outside the filled path.** -/
theorem out_fill (hE : Ey d τ E y P) (hlow : ∀ M, ∃ R, ∀ z ∈ Hc, R < z.im → (E z).re < M) (S : Sl a c d) (h : Crv X y κ) {z : ℂ} (hz : z ∈ H) (hn : E z ∉ Bd a c) :
    gp z ∉ coverFill X.trace := by
  -- one open connected side with a point over the past
  obtain ⟨V, hVo, hVc, hV, hzV, n, hnV⟩ : ∃ V : Set ℂ, IsOpen V ∧ IsPreconnected V ∧ Disjoint V (Bd a c) ∧ E z ∈ V ∧ ∃ n : ℤ, deck n (d.L τ) ∈ V := by
    by_cases h1 : E z ∈ downSet a.pos
    · obtain ⟨N, hN⟩ := N55_1Fin.low_down S.str.la (d.L τ)
      obtain ⟨-, h2, -, -, -, h3, -⟩ := S.str.la.sides
      exact ⟨_, h2, h3, Set.disjoint_left.2 fun w hw hB => hB.1 hw, h1, N, hN N le_rfl⟩
    · obtain ⟨N, hN⟩ := N55_1Fin.high_up S.str.lc (d.L τ)
      obtain ⟨h2, -, -, -, h3, -, -⟩ := S.str.lc.sides
      exact ⟨_, h2, h3, Set.disjoint_left.2 fun w hw hB => hB.2 hw, not_not.1 fun h4 => hn ⟨h1, h4⟩, N, hN N le_rfl⟩
  have hVp : IsPathConnected V := (hVo.isConnected_iff_isPathConnected).1 ⟨⟨_, hzV⟩, hVc⟩
  obtain ⟨γ, hγ⟩ := hVp.joinedIn _ hzV _ hnV
  have hUo : IsOpen (E '' H) := ex_open hE QuantumZipper.isOpen_H Subset.rfl
  let g : ℝ → ℂ := fun s => γ.extend s
  have hg : Continuous g := γ.continuous_extend
  have hgV : ∀ s, g s ∈ V := fun s => by
    have : g s ∈ range γ := by rw [← γ.extend_range]; exact ⟨s, rfl⟩
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact hγ u
  -- the first time outside the domain of the past
  let B : Set ℝ := Icc 0 1 ∩ g ⁻¹' (E '' H)ᶜ
  have hB : IsCompact B := isCompact_Icc.inter_right (hUo.isClosed_compl.preimage hg)
  have hB1 : (1:ℝ) ∈ B := ⟨⟨zero_le_one, le_rfl⟩, by
    show γ.extend 1 ∉ _
    rw [γ.extend_one]
    rintro ⟨w, hw, e⟩
    exact hE.out w hw n τ le_rfl e⟩
  obtain ⟨s, hsB, hs⟩ := hB.exists_isLeast ⟨1, hB1⟩
  have hs0 : 0 < s := lt_of_le_of_ne hsB.1.1 fun e => hsB.2 (by
    rw [← e]; show γ.extend 0 ∈ _
    rw [γ.extend_zero]; exact ⟨z, hz, rfl⟩)
  have hin : ∀ u ∈ Ico 0 s, g u ∈ E '' H := fun u hu => by
    by_contra h1
    exact absurd (hs ⟨⟨hu.1, hu.2.le.trans hsB.1.2⟩, h1⟩) (not_le.2 hu.2)
  have hinj : InjOn E H := fun z hz w hw e => hE.inj z hz w (hE.sub hw) e
  let e := Function.invFunOn E H
  have he : ∀ {w}, w ∈ E '' H → e w ∈ H ∧ E (e w) = w := fun hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have hec : ContinuousOn e (E '' H) := by
    rw [continuousOn_open_iff hUo]
    intro O hO
    have : E '' H ∩ e ⁻¹' O = E '' (H ∩ O) := by
      ext w; constructor
      · rintro ⟨hw, hO⟩; exact ⟨e w, ⟨(he hw).1, hO⟩, (he hw).2⟩
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
        refine ⟨⟨v, h1, rfl⟩, ?_⟩
        show e (E v) ∈ O
        rwa [hinj (he ⟨v, h1, rfl⟩).1 h1 (he ⟨v, h1, rfl⟩).2]
    rw [this]; exact ex_open hE (QuantumZipper.isOpen_H.inter hO) inter_subset_left
  let A : Set ℂ := (e ∘ g) '' Ico 0 s
  have hA : IsPreconnected A := isPreconnected_Ico.image _ (hec.comp hg.continuousOn hin)
  have hzA : z ∈ A := ⟨0, ⟨le_rfl, hs0⟩, by
    show e (γ.extend 0) = z
    rw [γ.extend_zero]; exact hinj (he ⟨z, hz, rfl⟩).1 hz (he ⟨z, hz, rfl⟩).2⟩
  have hP := ex_proper hE hlow (isCompact_Icc.image hg : IsCompact (g '' Icc 0 1))
  have hAP : A ⊆ {z | z ∈ Hc \ P ∧ E z ∈ g '' Icc 0 1} := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := he (hin u hu)
    exact ⟨hE.sub h1.1, u, ⟨hu.1, hu.2.le.trans hsB.1.2⟩, h1.2.symm⟩
  have hclA : IsCompact (closure A) := hP.of_isClosed_subset isClosed_closure (closure_minimal hAP hP.isClosed)
  have hclP : closure A ⊆ {z | z ∈ Hc \ P ∧ E z ∈ g '' Icc 0 1} := closure_minimal hAP hP.isClosed
  obtain ⟨v, hv, hvH⟩ : ∃ v ∈ closure A, v ∉ H := by
    by_contra hcon
    push Not at hcon
    have h1 : IsClosed (E '' closure A) := (hclA.image_of_continuousOn (hE.cE.mono fun w hw => (hclP hw).1)).isClosed
    have h2 : g '' Ico 0 s ⊆ E '' closure A := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, subset_closure ⟨u, hu, rfl⟩, (he (hin u hu)).2⟩
    have h3 : g s ∈ closure (g '' Ico 0 s) := by
      have : s ∈ closure (Ico 0 s) := by rw [closure_Ico hs0.ne]; exact ⟨hs0.le, le_rfl⟩
      exact image_closure_subset_closure_image hg ⟨s, this, rfl⟩
    obtain ⟨w, hw, e⟩ := closure_minimal h2 h1 h3
    exact hsB.2 ⟨w, hcon w hw, e⟩
  have hA' : IsPreconnected (insert v A) := hA.subset_closure (subset_insert _ _) (insert_subset hv subset_closure)
  refine off_fill h (fun t => (hE.yH t).1) hA' ?_ (mem_insert _ _) (not_lt.1 hvH) (Or.inr hzA)
  rw [Set.disjoint_left]
  rintro w hw ⟨t, rfl⟩
  have h1 : E (y t) ∈ g '' Icc 0 1 := (hclP (insert_subset hv subset_closure hw)).2
  obtain ⟨u, -, e⟩ := h1
  exact Set.disjoint_left.1 hV (hgV u) (by rw [e, hE.tim]; exact S.band _)

/-- **Near the target the band is in the filled path.** -/
theorem in_fill (hE : Ey d τ E y P) (S : Sl a c d) (h : Crv X y κ) (hlow : ∀ M, ∃ R, ∀ z ∈ Hc, R < z.im → (E z).re < M) :
    ∃ B, ∀ z ∈ H, B < z.im → E z ∈ Bd a c → gp z ∈ coverFill X.trace := by
  obtain ⟨R0, h0⟩ := hE.high 1
  obtain ⟨R, hR⟩ := S.cap R0
  obtain ⟨B, hB⟩ := hlow R
  refine ⟨B, fun z hz hzB hb => ?_⟩
  -- a point of the path in the half-plane is one of the later path
  have key : ∀ w ∈ H, ∀ t, d.L t = E w → w ∈ range y := fun w hw t e => by
    rcases le_or_gt t τ with h1 | h1
    · exact absurd (by rw [e]; simp [deck]) (hE.out w hw 0 t h1)
    · refine ⟨(t - τ).toNNReal, (hE.inj w hw _ (hE.yH _) ?_).symm⟩
      rw [hE.tim, Real.coe_toNNReal _ (by linarith), ← e]; congr 1; ring
  have hTc : IsClosed X.trace := N9_8.isClosed_trace _
  unfold coverFill
  intro hK
  set K := connectedComponentIn X.traceᶜ (north (-1)) with hKd
  have hzT : gp z ∉ X.trace := connectedComponentIn_subset _ _ hK
  have hzy : z ∉ range y := fun h1 => hzT (by rw [h.trace]; exact Or.inl ⟨z, h1, rfl⟩)
  rcases hR _ hb (hB z (H_sub hz) hzB) with ⟨t, e⟩ | hG
  · exact hzy (key z hz t e)
  have hYc : IsClosed (range y) := by
    have : range y = gp ⁻¹' X.trace := by
      ext w; rw [h.trace]; constructor
      · exact fun hw => Or.inl ⟨w, hw, rfl⟩
      · rintro (⟨w', hw', e⟩ | h1)
        · rwa [← gp_inj e]
        · exact absurd h1 (gp_ne w)
    rw [this]; exact hTc.preimage gp_cont
  set G := connectedComponentIn (H \ range y) z with hGd
  have hzG : z ∈ G := mem_connectedComponentIn ⟨hz, hzy⟩
  have hGs : G ⊆ H \ range y := connectedComponentIn_subset _ _
  have hGo : IsOpen G := (QuantumZipper.isOpen_H.sdiff hYc).connectedComponentIn
  have hG1 : ∀ w ∈ G, 1 < w.im := fun w hw => h0 w (hE.sub (hGs hw).1) (hG (E '' G) (isPreconnected_connectedComponentIn.image _ (hE.cE.mono fun w hw => hE.sub (hGs hw).1))
    ⟨z, hzG, rfl⟩ (by
      rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hW
      obtain ⟨t, e⟩ := S.wall _ hW
      exact (hGs hw).2 (key w (hGs hw).1 t e)) _ ⟨w, hw, rfl⟩)
  have hcl : closure G ⊆ {w : ℂ | 1 ≤ w.im} := closure_minimal (fun w hw => (hG1 w hw).le) (isClosed_le continuous_const Complex.continuous_im)
  have h00 : pt 0 ∈ X.trace := by rw [h.trace]; exact Or.inr rfl
  have hK' : IsPreconnected (gc '' K) := isPreconnected_connectedComponentIn.image _ (gc_cont.mono fun x hx e =>
    connectedComponentIn_subset _ _ hx (by rw [show x = pt 0 from e]; exact h00))
  have hKy : ∀ w ∈ gc '' K, w ∉ range y := by
    rintro _ ⟨x, hx, rfl⟩ h1
    have hx' := connectedComponentIn_subset _ _ hx
    refine hx' ?_
    rw [h.trace]; exact Or.inl ⟨_, h1, gp_gc fun e => hx' (by rw [e]; exact h00)⟩
  have hsub : gc '' K ⊆ G := by
    refine hK'.subset_left_of_subset_union hGo (isClosed_closure (s := G)).isOpen_compl (Set.disjoint_left.2 fun w hw hw' => hw' (subset_closure hw)) (fun w hw => ?_)
      ⟨z, ⟨_, hK, gc_gp z⟩, hzG⟩
    by_cases hwc : w ∈ closure G
    · left
      have hwH : w ∈ H \ range y := ⟨show 0 < w.im from lt_of_lt_of_le one_pos (hcl hwc), hKy w hw⟩
      obtain ⟨v, hv1, hv2⟩ := _root_.mem_closure_iff.1 hwc _ ((show IsOpen H from QuantumZipper.isOpen_H).sdiff hYc).connectedComponentIn (mem_connectedComponentIn hwH)
      rw [hGd, connectedComponentIn_eq hv2, ← connectedComponentIn_eq hv1]
      exact mem_connectedComponentIn hwH
    · exact Or.inr hwc
  obtain ⟨s₀, hs, e⟩ := south
  have hN : north (-1) ∈ K := by
    refine mem_connectedComponentIn fun h1 => ?_
    rw [h.trace, ← e] at h1
    rcases h1 with ⟨_, ⟨t, rfl⟩, e'⟩ | h1
    · have := (hE.yH t).1
      rw [gp_inj e'] at this
      have h2 : 0 ≤ (-(s₀ : ℂ) * Complex.I).im := this
      simp at h2; linarith
    · exact gp_ne _ h1
  have h1 := hG1 _ (hsub ⟨_, hN, by rw [← e, gc_gp]⟩)
  simp at h1; linarith

end

end IGBlueprint.Lib.N72_0Fin.Wls
